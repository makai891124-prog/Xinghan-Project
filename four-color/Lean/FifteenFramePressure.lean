import FifteenFrameHue

/-!
无错报的配色目标也无法省下一问。四个无比较方向先占叶子。要在编号 6 的表中区分两个词，必有一次分支让这四个方向完全走不到。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

/-- At each leaf supply a color shared by all admitted states. -/
inductive PaintTree : (State n → Prop) → Nat → Prop where
  | done {p t} (ok : ∃ out, Proper (web n) out ∧ ∀ x, p x → Fits x out) : PaintTree p t
  | branch {p t} (q : Query n) (step : ∀ b, PaintTree (fun x => p x ∧ read x q=b) t) :
      PaintTree p (t+1)

theorem toColors {p : State n → Prop} {t} (h : Learn read p t) : PaintTree p t := by
  induction h with
  | @done p t u =>
    by_cases k : ∃ x, p x
    · obtain ⟨x,r⟩ := k
      apply PaintTree.done
      refine ⟨sample x false,paints _ _,fun y a => ?_⟩
      rw [←u _ _ r a]
      exact ⟨false,fun _ _ => Iff.rfl⟩
    exact .done ⟨sample (0,zero n) false,paints _ _,fun y a => (k ⟨y,a⟩).elim⟩
  | branch q _ ih => exact .branch q ih

theorem excludes (q : Query n) (x y : Word n) (z : read (6,x) q ≠ read (6,y) q)
    (a : Quiet) (w : Word n) : read (state a w) q=false := by
  obtain ⟨p,u,v⟩ := projection q
  have g : wide (diff x y) p=true := by
    have h : (read (6,x) q ^^ read (6,y) q)=wide (diff x y) p := v _ _
    rw [←h]
    generalize read (6,x) q=b at *
    generalize read (6,y) q=c at *
    cases b <;> cases c <;> first | rfl | contradiction
  have l : read (state a w) q=calm a w p := u _ _
  rw [l]
  cases p <;> first | rfl | contradiction

variable {m : Nat}
theorem pressure {p : State n → Prop} {t} (tree : PaintTree p t)
    (f : Word m → State n) (inj : Function.Injective f)
    (quiet : ∀ x, ∃ a w, f x=state a w) (u : Spent m)
    (one : ∀ x, u x≤1) (live : ∀ x, 0<u x → p (f x)) :
    amount m u≤2^t ∧ (∀ w v, p (6,w) → p (6,v) → w≠v → amount m u<2^t) := by
  induction tree generalizing u with
  | @done p t ok =>
    obtain ⟨out,_,h⟩ := ok
    have a (x) : parity (f x).1=false := by
      obtain ⟨i,w,d⟩ := quiet x
      rw [d];exact quiet_off _
    have g := one_sum one (fun x y i j =>
      inj (coherence ((a x).trans (a y).symm) (h _ (live _ i)) (h _ (live _ j))))
    have b := pow_enough t
    refine ⟨by omega,fun w v i j d => ?_⟩
    exact (d (congrArg Prod.snd (coherence (x:=(6,w)) (y:=(6,v)) rfl (h _ i) (h _ j)))).elim
  | @branch p t k _ ih =>
    let g (b : Bool) (x : Word m) := if read (f x) k=b then u x else 0
    have l : u=(fun x => g false x + g true x) := by
      funext x; unfold g;cases read (f x) k <;> simp
    have r (b : Bool) := ih b (g b)
      (by intro x;unfold g;split;exact one x;omega)
      (by intro x d;unfold g at d;split at d
          next e => exact ⟨live x d,e⟩
          omega)
    rw [l,sum_add,Nat.pow_succ]
    have i := (r false).1
    have j := (r true).1
    refine ⟨by omega,fun w v a b d => ?_⟩
    by_cases y : read (6,w) k=read (6,v) k
    · have h := (r _).2 w v ⟨a,y⟩ ⟨b,rfl⟩ d
      cases e : read (6,v) k <;> rw [e] at h <;> omega
    have t₀ : amount m (g true)=0 := by
      apply empty_sum;intro x
      obtain ⟨q,z,h⟩ := quiet x
      simp [g,h,excludes k w v y]
    have pos := pow_enough t
    omega


def pack2 (a b : Bool) : Quiet := ⟨a.toNat+2*b.toNat,by cases a <;> cases b <;> decide⟩
def add2 (w : Word (n+2)) : State n := state (pack2 (w 0) (w 1)) (fun i => w ⟨i.val+2,by omega⟩)

theorem two_inj : Function.Injective (@add2 n) := by
  have k : ∀ a b r s, pack2 a b=pack2 r s → a=r ∧ b=s := by decide
  intro x y h
  have t : pack2 (x 0) (x 1)=pack2 (y 0) (y 1) := image_inj (congrArg Prod.fst h)
  have z := k _ _ _ _ t
  have e : (fun i : Fin n => x ⟨i.val+2,by omega⟩)=(fun i : Fin n => y ⟨i.val+2,by omega⟩) := by
    apply state_inj (pack2 (x 0) (x 1))
    rw [t]
    simpa only [add2,t] using h
  funext i
  by_cases g : i.val<2
  · have h₀ : (0 : Fin (n+2)).val=0 := rfl
    have h₁ : (1 : Fin (n+2)).val=1 := rfl
    have u : i=0 ∨ i=1 := by omega
    rcases u with rfl|rfl
    · exact z.1
    exact z.2
  let j : Fin n := ⟨i.val-2,by omega⟩
  have w : (⟨j.val+2,by omega⟩ : Fin (n+2))=i := by apply Fin.ext;dsimp [j];omega
  rw [←w]
  exact congrFun e j

theorem color_need {t} (g : 0<n) (h : PaintTree (n:=n) (fun _ => True) t) : n+3≤t := by
  have u := pressure h add2 two_inj (fun w => ⟨_,_,rfl⟩) (fun _ => 1)
    (fun _ => Nat.le_refl _) (fun _ _ => True.intro)
  have r := u.2 (zero n) _ True.intro True.intro (neighboring _ ⟨0,g⟩)
  rw [uniform,Nat.mul_one] at r
  apply Nat.le_of_not_gt
  intro d
  have k : 2^t≤2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem color_achieved (n : Nat) : PaintTree (n:=n) (fun _ => True) (n+3) :=
  toColors adaptive

end Xinghan.Marked.Contact.Span.Echo.Compass
