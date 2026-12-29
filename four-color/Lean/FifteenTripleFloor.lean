import FifteenTripleRepair

/-!
两边要能在同一个标准外线赋值上读到非零值。最低费用之和向上取到三的倍数给出第一道下界。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {j k : P} {a b' : Nat}

open Mode

/-- The set of exponents obtainable at an exact internal cost. -/
def At (s : List E) (f : List (Star E)) (v : Star E) (n : Nat) (i : P) :=
  ∃ d, mass s d = n ∧ sample s f v d = exp i

structure Least (s : List E) (f : List (Star E)) (v : Star E) (n : Nat) : Prop where
  seen : ∃ i, At s f v n i
  lower : ∀ d, sample s f v d ≠ 0 → n ≤ mass s d

def Locked (s t : List E) (f g : List (Star E)) (v : Star E) (a b : Nat) :=
  (a+b)%3=0 ∧ ∀ i j, At s f v a i → At t g v b j → i+j=.z

theorem needed (p : Join s t f g v) (h : score (f++g) d ≠ 0) :
    sample s f v d ≠ 0 ∧ sample t g v d ≠ 0 := by
  rw [glue p,adjustment,adjust] at h
  constructor
  · intro l
    simp [inactive l,both,trace_off] at h
  intro r
  rw [inactive r] at h
  cases z : summary s f v d <;> simp [z,both,trace_off] at h

theorem existence (p : Join s t f g v) :
    (∃ d, score (f++g) d ≠ 0) ↔ (∃ d, sample s f v d ≠ 0) ∧
      (∃ b, sample t g v b ≠ 0) := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨⟨d,(needed p h).1⟩,⟨d,(needed p h).2⟩⟩
  rintro ⟨⟨d,l⟩,⟨b,r⟩⟩
  refine ⟨repair v s t f g d b,?_⟩
  rw [(build p (exp_unpack l).symm (exp_unpack r).symm).1]
  exact one_nz

theorem multiple {fs : List (Star E)} (h : score fs d ≠ 0) : mass (names fs) d % 3 = 0 :=
  by
    rw [mass_mod,charge_law _ (names_nodup _) _ (names_cover _) d h]
    rfl

theorem base_bound (p : Join s t f g v) (l : Least s f v a) (r : Least t g v b')
    (h : score (f++g) d ≠ 0) : target (a+b') ≤ mass (names (f++g)) d := by
  obtain ⟨u,w⟩ := needed p h
  have m := multiple h
  have z := split_cost p d
  have y := l.lower d u
  have x := r.lower d w
  unfold target
  omega

omit [DecidableEq E] in
theorem cut_mod (s t : List E) (d b : E → P) :
    (mass s d + mass t b)%3 = dots (charge s d + charge t b) := by
  rw [Nat.add_mod,mass_mod,mass_mod]
  cases charge s d <;> cases charge t b <;> decide

theorem blank_cost (h : Star P) (k : cost h=0) : h=(P.z,P.z,P.z) := by
  obtain ⟨i,j,u⟩ := h
  cases i <;> cases j <;> cases u <;> simp [cost,dots] at k ⊢

end Xinghan.Marked.Triple
