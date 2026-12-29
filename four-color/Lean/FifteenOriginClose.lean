import FifteenOriginRoute

/-!
所有合法有限时序的积为正，等价于存在一份逐点标定。证明保留回路最后一条边，允许重复顶点与折返。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

def Allowed (A : S → S → Prop) (h : 0 < n) (p : Fin n → S) :=
  ∀ i, A (p i) (p (Compass.step h i))

def Sound (A : S → S → Prop) (w : S → S → Bool) :=
  ∀ k, ∀ h : 0 < k, ∀ p : Fin k → S, Allowed A h p →
    holonomy (circuit h p w) = .pos

def restrict (n : Nat) (q : Nat → S) (i : Fin n) := q i.val

theorem at_end {q : Nat → S} (h : 0 < n) (z : q n = q 0) (k : Fin n) :
    restrict n q (Compass.step h k) = q (k.val+1) := by
  change q ((k.val+1)%n) = _
  by_cases m : k.val+1=n
  · rw [m,Nat.mod_self,z]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem complete {q : Nat → S} (h : 0 < n) (z : q n = q 0) (m : Uses A q n) :
    Allowed A h (restrict n q) := by
  intro i; rw [at_end h z]; exact m _ i.isLt

theorem same_product {q : Nat → S} (h : 0 < n) (z : q n = q 0) (w : S → S → Bool) :
    holonomy (circuit h (restrict n q) w) = pathSign w q n := by
  apply signProd_congr
  intro i m
  rw [dite_eq_left m,circuit,at_end h z]; rfl

theorem time_route (t : Sound A w) : Stable A w := by
  intro i x a
  obtain ⟨k,f,l,r,u,z⟩ := unroll a
  apply spin_inj.mp
  rw [← z]
  cases k with
  | zero => rfl
  | succ k =>
    have h : 0 < k+1 := Nat.zero_lt_succ k
    have e := r.trans l.symm
    rw [← same_product h e]
    exact t _ h _ (complete h e u)

theorem solved (m : Solves A w f) : Sound A w := by
  intro k h p u
  apply (mobius_section_iff_trivial_holonomy h _).mp
  refine ⟨fun i => spin (f (p i)),fun i => ?_⟩
  change spin (f (p (Compass.step h i))) = spin (w (p i) (p (Compass.step h i))) * spin (f (p i))
  rw [← m _ _ (u i),← spin_xor,Bool.xor_comm _ (f (p i)),xcancel]

theorem orientation (m : BothWays A) (q : Alt w) :
    Sound A w ↔ ∃ f, Solves A w f := by
  refine ⟨fun u => (feasible m q).mpr (time_route u),?_⟩
  rintro ⟨_,u⟩
  exact solved u

end Xinghan.Marked.Moving
