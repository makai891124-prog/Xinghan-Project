import RimProbeJoinSquare

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

def cutOut (K : Finset V) (r s v : V) := v ∉ K ∧ v ≠ r ∧ v ≠ s

def pocket (R : V → V → Prop) (K S : Finset V) (r t s : V) : Finset V :=
  S.filter (Kempe.Walk (outOf R K) (cutOut K r s) t)

variable {r s t : V}

lemma in_pocket : v ∈ pocket R K S r t s ↔ v ∈ S ∧ Kempe.Walk (outOf R K) (cutOut K r s) t v :=
  Finset.mem_filter

lemma pocket_avoid (m : v ∈ pocket R K S r t s) : cutOut K r s v :=
  (in_pocket.mp m).2.ends

lemma pocket_exit (m : v ∈ pocket R K S r t s) (w₁ : w ∈ S)
    (h : R v w) (o : w ∉ pocket R K S r t s) : w ∈ K ∨ w = r ∨ w = s := by
  by_contra no
  obtain ⟨p,t⟩ := not_or.mp no
  exact o (in_pocket.mpr ⟨w₁,(in_pocket.mp m).2.step
    (.inl ⟨h,(pocket_avoid m).1,p⟩) ⟨p,not_or.mp t⟩⟩)

lemma pocket_short (z : RimArc (outOf R K) u)
    (e : a < b) (f : b < c) (d : outOf R K (u a) (u c))
    (m : u i ∈ pocket R K S (u a) (u b) (u c)) : i < c := by
  have n : i ≠ c := fun q => (pocket_avoid m).2.2 (congrArg u q)
  by_contra o
  have w : Kempe.Walk (outOf R K) (fun v => v = u a ∨ v = u c) (u a) (u c) :=
    (Kempe.Walk.start (.inl rfl)).step (.inl d) (.inr rfl)
  apply z.split e f (lt_of_le_of_ne (le_of_not_gt o) n.symm)
  exact ⟨_,_,w,(in_pocket.mp m).2,fun _ s t => s.elim t.2.1 t.2.2⟩

lemma four_inj {i j k l : V} (a : i ≠ j) (b : i ≠ k) (c : i ≠ l)
    (d : j ≠ k) (e : j ≠ l) (f : k ≠ l) : Injective (fourSlots i j k l) := by
  intro r s h
  have ind (P : Fin 4 → Prop) (w : P 0) (x : P 1) (y : P 2) (z : P 3) : ∀ u, P u := by
    intro u
    match u with
    | 0 => exact w
    | 1 => exact x
    | 2 => exact y
    | 3 => exact z
  revert r s
  apply ind
  all_goals apply ind
  all_goals intro h
  all_goals first | rfl | exact (a h).elim | exact (a h.symm).elim | exact (b h).elim |
    exact (b h.symm).elim | exact (c h).elim | exact (c h.symm).elim | exact (d h).elim |
    exact (d h.symm).elim | exact (e h).elim | exact (e h.symm).elim | exact (f h).elim | exact (f h.symm).elim

end Frontier

end Xinghan.Plane
