import FifteenFrameShadow

/-!
实际问题按长度和两类距离投影。能在任意两个状态间提供给定距离的问卷，必须同时付清两种距离成本。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

def cost (x y : Bool) := (x ^^ y).toNat

theorem cost_le (x y) : cost x y ≤ 1 := by cases x <;> cases y <;> decide
theorem cost_zero (x y) : cost x y=0 ↔ x=y := by cases x <;> cases y <;> decide

def dist (x y : State n) : List (Query n) → Nat
 | [] => 0
 | q::s => cost (read x q) (read y q)+dist x y s

def Safe (d : Nat) (s : List (Query n)) :=
  ∀ x y, x≠y → d≤dist x y s

def Narrow (d : Nat) (s : List (Query n)) :=
  ∀ x y, parity x.1=parity y.1 → x≠y → d≤dist x y s

theorem restrict {d} {s : List (Query n)} (h : Safe d s) : Narrow d s :=
  fun x y _ => h x y

theorem dist_add (x y : State n) (r s) : dist x y (r++s)=dist x y r+dist x y s := by
  induction r with
  | nil => simp [dist]
  | cons q r ih => simp [dist,ih,Nat.add_assoc]

def difference (a : Quiet) (w : Word n) (b : Quiet) (v : Word n) :
    List (Shadow n) → Nat
  | [] => 0
  | q::s => cost (calm a w q) (calm b v q)+difference a w b v s

def links : List (Shadow n) → List Link
  | [] => []
  | .bridge l :: s => l :: links s
  | _ :: s => links s

def records (r : List (Query n)) (s : List (Shadow n)) :=
  r.length=s.length ∧
  (∀ a w b v, dist (state a w) (state b v) r=difference a w b v s) ∧
  (∀ x y, dist (6,x) (6,y) r=hits (diff x y) (links s))

theorem tally (w : Word n) (p : Shadow n) s :
    (wide w p).toNat+hits w (links s)=hits w (links (p::s)) := by
  cases p <;> simp [wide,links,hits]

theorem shadows (r : List (Query n)) : ∃ s, records r s := by
  induction r with
  | nil => exact ⟨[],rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  | cons q r ih =>
    obtain ⟨s,len,h,g⟩ := ih
    obtain ⟨p,u,v⟩ := projection q
    refine ⟨p::s,by simp [len],?_,?_⟩
    · intro a w b z
      have a₁ : read (state a w) q=calm a w p := u _ _
      have b₁ : read (state b z) q=calm b z p := u _ _
      rw [dist,a₁,b₁,h,difference]
    intro x y
    have c : (read (6,x) q ^^ read (6,y) q)=wide (diff x y) p := v _ _
    rw [dist,g,cost,c,tally]

structure Paid (d : Nat) (s : List (Shadow n)) : Prop where
  known : ∀ a b x y, a≠b ∨ x≠y → d≤difference a x b y s
  probe : ∀ x : Word n, x≠zero n → d≤hits x (links s)

theorem pays {d} {r : List (Query n)} {s} (g : Narrow d r) (h : records r s) : Paid d s := by
  constructor
  · intro a b x y z
    rw [←h.2.1]; apply g
    · exact (quiet_off a).trans (quiet_off b).symm
    intro eq
    have t : a=b := image_inj (congrArg Prod.fst eq)
    subst b
    exact z.elim (fun f => f rfl) (fun f => f (state_inj _ _ _ eq))
  intro x a
  have y : diff x (zero n)=x := by funext i;simp [diff,zero]
  have k := g (6,x) (6,zero n) rfl (fun e => a (congrArg Prod.snd e))
  rw [h.2.2,y] at k
  exact k

end Xinghan.Marked.Contact.Span.Echo.Compass
