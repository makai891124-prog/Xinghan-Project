import TreeSites

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {u v : List Bool} {d f : Bool} {G H : Finset Shape}

/-- Insert one leaf to the left (false) or right (true) of a marked subtree. -/
def sprout : Shape → List Bool → Bool → Shape
  | t, [], false => fork leaf t
  | t, [], true => fork t leaf
  | leaf, _ :: _, _ => leaf
  | fork l r, false :: u, d => fork (sprout l u d) r
  | fork l r, true :: u, d => fork l (sprout r u d)

lemma spot_grows (h : u ∈ spots true T) (d : Bool) :
    deg (sprout T u d) = deg T + 1 ∧ u ++ [d] ∈ spots false (sprout T u d) := by
  induction u generalizing T with
  | nil =>
    cases d <;> rw [sprout,List.nil_append]
    · exact ⟨by simp [deg,Nat.add_comm],(down_l false leaf T []).mpr (by simp [spots])⟩
    exact ⟨by simp [deg],(down_r false T leaf []).mpr (by simp [spots])⟩
  | cons f u ih =>
    cases T with
    | leaf => simp [spots] at h
    | fork l r =>
      cases f
      · rw [down_l] at h
        obtain ⟨g,s⟩ := ih h
        rw [sprout,deg,deg,g,List.cons_append,down_l]
        exact ⟨by omega,s⟩
      rw [down_r] at h
      obtain ⟨g,s⟩ := ih h
      rw [sprout,deg,deg,g,List.cons_append,down_r]
      exact ⟨by omega,s⟩

lemma same_site (h : u ∈ spots true T) (k : u ∈ spots true U)
    (e : sprout T u d = sprout U u d) : T = U := by
  induction u generalizing T U with
  | nil => cases d <;> simpa only [sprout,Shape.fork.injEq,true_and,and_true] using e
  | cons f u ih =>
    cases T with
    | leaf => simp [spots] at h
    | fork l r =>
      cases U with
      | leaf => simp [spots] at k
      | fork a b =>
        cases f
        · rw [down_l] at h k
          rw [sprout,sprout,Shape.fork.injEq] at e
          rw [ih h k e.1,e.2]
        rw [down_r] at h k
        rw [sprout,sprout,Shape.fork.injEq] at e
        rw [ih h k e.2,e.1]

lemma grow_undo (h : u ∈ spots true T) (k : v ∈ spots true U)
    (e : sprout T u d = sprout U v f) (a : u ++ [d] = v ++ [f]) :
    T = U ∧ u = v ∧ d = f := by
  have j : d = f := List.singleton_inj.mp (List.append_inj_right' a rfl)
  subst f
  have m := List.append_cancel_right a
  subst v
  exact ⟨same_site h k e,rfl,rfl⟩

end Canopy

end Xinghan.Plane
