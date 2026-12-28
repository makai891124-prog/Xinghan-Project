import FourteenJointHitResult

/-! 半圈转动把两个坐标的次序都反过来。用同一个目标符号去读同一个点。 -/

namespace Xinghan.Joint.HalfTurn

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
variable {X F I : Type} {K : F → X → Prop} {S T : X → Prop} {A B : F × F → Prop}
  {p q : X} {f g : F} {φ : I → F}

open JointHit (single hits leaves pins separates)
open RotatingField (half sheet Frame)
variable {R : Type} [LE R] {H : F → X → R × R} {i j : F}

def order_flip (H : F → X → R × R) (i j : F) :=
  ∀ p q, ((H i p).1 ≤ (H i q).1 ↔ (H j q).1 ≤ (H j p).1) ∧
    ((H i p).2 ≤ (H i q).2 ↔ (H j q).2 ≤ (H j p).2)

def view (H : F → X → R × R) (i : F) (p : X) : RotatingField.Frame F R := (i,H i p)

def window (H : F → X → R × R) (i : F) (α : Color) (p q r : X) :=
  half α.1 (H i p).1 (H i r).1 ∧ half α.1 (H i r).1 (H i q).1 ∧
  half α.2 (H i p).2 (H i r).2 ∧ half α.2 (H i r).2 (H i q).2

theorem turn (h : order_flip H i j) (p q : X) (α : Color) :
    sheet H α (view H j q) p ↔ sheet H α (view H i p) q := by
  obtain ⟨a,b⟩ := h p q
  obtain ⟨c,d⟩ := h q p
  cases l : α.1 <;> cases k : α.2 <;> simp only [sheet,view,half,l,k,
    Bool.false_eq_true,ite_true,ite_false] <;> exact and_congr (by first | exact a.symm | exact c.symm)
      (by first | exact b.symm | exact d.symm)

theorem box (h : order_flip H i j) (p q r : X) (α : Color) :
    sheet H α (view H i p) r ∧ sheet H α (view H j q) r ↔ window H i α p q r := by
  rw [turn h]
  simp only [window,view,sheet]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,c,b,d⟩,fun ⟨a,c,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

theorem detect (h : order_flip H i j) (p q : X) (α : Color) :
    hits (sheet H α) S (view H i p,view H j q) ↔ ∃ r, S r ∧ window H i α p q r :=
  exists_congr fun r => and_congr_right fun _ => box h p q r α

theorem meet (a : ∀ r t : R, r ≤ t → t ≤ r → r = t) {r t : R} {b : Bool}
    (h : half b r t) (u : half b t r) : t = r := by
  cases b
  · exact a _ _ h u
  exact a _ _ u h

theorem at_center (u : ∀ r : R, r ≤ r) (H : F → X → R × R) (α : Color)
    (i : F) (p : X) : sheet H α (view H i p) p := by
  cases l : α.1 <;> cases k : α.2 <;> simp only [sheet,view,half,l,k,
    Bool.false_eq_true,ite_true,ite_false] <;> exact ⟨u _,u _⟩

variable (reflR : ∀ r : R, r ≤ r)
  (anti : ∀ r t : R, r ≤ t → t ≤ r → r = t)
  (faith : ∀ p q, H i p = H i q → p = q)
  (flip : order_flip H i j)

include reflR anti faith flip in
theorem pinpoint (α : Color) (p : X) :
    pins (sheet H α) p (view H i p) (view H j p) := by
  refine ⟨at_center reflR _ _ _ _,at_center reflR _ _ _ _,fun q a b => ?_⟩
  obtain ⟨u,v,w,t⟩ := (box flip p p q α).mp ⟨a,b⟩
  exact faith q p (Prod.ext (meet anti u v) (meet anti w t))

include reflR anti faith flip in
theorem inverse (α : Color) (S : X → Prop) :
    leaves (sheet H α) (hits (sheet H α) S) = S :=
  JointHit.inverse (fun p => ⟨_,_,pinpoint reflR anti faith flip α p⟩) S

end Xinghan.Joint.HalfTurn
