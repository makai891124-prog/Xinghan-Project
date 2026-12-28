import FifteenFrameStrip

/-!
在距离三的问卷前加任意份距离二的问卷。三种询问恰把所有方向分开。在有比较能力的一侧，圈与补问还要区分同方向上的不同词。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

def path (n : Nat) (c : Bool) :=
  if c then cycle n ++ ties (half n) (half n) else cycle n

def extra (n : Nat) (c : Bool) := (path n c).map (cross n c)

theorem cycle_le (c : Bool) (x y : State n) :
    dist x y (ringQ n c) ≤ dist x y (extra n c) := by
  cases c with
  | false => exact Nat.le_refl _
  | true =>
    simp [extra,path,ringQ,dist_add]

theorem extra_cost (c : Bool) (f : Face) (p : parity f=true) (x y : Word n)
    (k : x≠y) : level c ≤ dist (f,x) (f,y) (extra n c) := by
  have w : diff x y≠zero n := fun h => k ((diff_zero x y).mp h)
  rw [extra,same_cycle _ p]
  cases c with
  | false => exact twice w
  | true =>
    have a := (fixed_upper (e:=1) (by decide) (n:=n))
    have b := (distance_iff _ _).mp a _ w
    simpa [level,path,schedule,copies] using b

def block (n : Nat) (c : Bool) := headQ n c ++ strip n c ++ extra n c

theorem robust (c : Bool) (k : 0<n) : Safe (level c) (block n c) := by
  rintro ⟨f,w⟩ ⟨g,v⟩ ne
  rw [block,dist_add,dist_add,head_cost]
  by_cases a : f=g
  · subst g
    have j : w≠v := fun h => ne (by rw [h])
    cases p : parity f with
    | true =>
      have h := extra_cost c f p w v j
      omega
    | false =>
      have e : ∃ i, w i≠v i := by
        apply Classical.byContradiction;intro no
        exact j (funext fun i => Classical.byContradiction fun t => no ⟨i,t⟩)
      obtain ⟨i,t⟩ := e
      have u := Nat.le_trans (local_bound c f _ _ p t) (strip_bound c _ _ w v i)
      omega
  let i : Fin n := ⟨0,k⟩
  have b := code_bound c f g (w i) (v i) a
  have t := strip_bound c f g w v i
  have u := Nat.le_trans (even_charge c f g w v) (cycle_le c _ _)
  omega

theorem len2 (n : Nat) : (block n false).length=4*n+3 := by
  have h := many_length (cell false) 3 (fun (_ : Fin n) => rfl) (List.finRange n)
  simp [block,strip,headQ,joints,extra,path,cycle,run_length,h]
  <;> omega

theorem len3 (n : Nat) : (block n true).length=6*n+4+(n+2)/2 := by
  have h := many_length (cell true) 5 (fun (_ : Fin n) => rfl) (List.finRange n)
  simp [block,strip,headQ,joints,extra,path,cycle,run_length,ties_length,half,h]
  <;> omega

def plan (n : Nat) : Nat → List (Query n)
  | 0 => clean n
  | 1 => block n true
  | e+2 => block n false ++ plan n (e+1)

def fee (n e : Nat) := if e=0 then 3*n+2 else
  n*(3*e+2)+(2*e+1)+((n+1)*e+(n+2)/2)


theorem plan_cost (n e : Nat) : (plan n e).length=fee n e := by
  match e with
  | 0 => exact clean_len n
  | 1 => rw [plan,len3,fee,ite_eq_right (by decide),Nat.mul_one];omega
  | e+2 =>
    rw [plan,List.length_append,len2,plan_cost n (e+1)]
    simp only [fee,Nat.succ_ne_zero,↓reduceIte]
    simp only [Nat.mul_succ]
    omega

theorem plan_safe (g : 0<n) (e : Nat) : Safe (2*e+1) (plan n e) := by
  match e with
  | 0 => exact perfect g
  | 1 => exact robust true g
  | e+2 =>
    intro x y u
    rw [plan,dist_add]
    have a : 2≤dist x y (block n false) := robust false g x y u
    have b := plan_safe g (e+1) x y u
    omega

theorem budget (g : 0<n) (e t : Nat) :
    (∃ s : List (Query n), Safe (2*e+1) s ∧ s.length≤t) ↔ fee n e≤t := by
  constructor
  · rintro ⟨s,u,a⟩
    cases e with
    | zero => exact Nat.le_trans (clean_need (restrict u)) a
    | succ e =>
      rw [fee,ite_eq_right (by omega)]
      exact Nat.le_trans (fixed_need g (restrict u)) a
  exact fun h => ⟨_,plan_safe g e,by rwa [plan_cost]⟩

end Xinghan.Marked.Contact.Span.Echo.Compass
