import RimProbeFactors

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

def onlyHere (R : V → V → Prop) (v : V) (f : V → Hue) (x : Hue) :=
  allows R v f x ∧ ∀ y, allows R v f y → y = x

lemma stuck {P : Hue → Prop} (s : pinnedTo P q0) (e : ¬ P q1) :
    P q2 ∧ ∀ y, P y → y = q2 := by
  refine ⟨s.1,?_⟩
  intro y r
  rcases palette_exhaust y with rfl|rfl|rfl|rfl
  · exact (s.2.1 r).elim
  · exact (e r).elim
  · rfl
  · exact (s.2.2 r).elim

lemma stuckRight {P : Hue → Prop} (s : pinnedTo P q1) (e : ¬ P q0) :
    P q2 ∧ ∀ y, P y → y = q2 := by
  refine ⟨s.1,?_⟩
  intro y r
  rcases palette_exhaust y with rfl|rfl|rfl|rfl
  · exact (e r).elim
  · exact (s.2.1 r).elim
  · rfl
  · exact (s.2.2 r).elim

lemma bad_factor (m : bias R u f < 0) :
    (pinnedTo (allows R (u 2) f) q0 ∧ 0 < scoreAt (allows R (u 5) f) q1) ∨
    (0 < scoreAt (allows R (u 2) f) q0 ∧ pinnedTo (allows R (u 5) f) q1) := by
  rw [← pinned_iff,← pinned_iff]
  rcases lt_trichotomy (scoreAt (allows R (u 2) f) q0) 0 with a|a|a
  · exact .inl ⟨a,lt_of_not_ge (fun b => (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos a.le b)) m)⟩
  · rw [bias,a,zero_mul] at m
    exact (lt_irrefl _ m).elim
  · exact .inr ⟨a,lt_of_not_ge (fun b => (not_lt.mpr (mul_nonneg a.le b)) m)⟩

variable [Fintype V]

theorem site_identity (d : Injective u)
    (h : Patch (allEdges R) u (validRows (allEdges R)))
    (b : (validRows (allEdges R)).Nonempty) :
    Apart R (u 2) (u 5) ∧
    ∑ f ∈ rest R u, bias R u f = -2 * scale u (validRows (allEdges R)) := by
  obtain ⟨f,m,t⟩ := h.twin b
  have p : f (u 2) = f (u 5) :=
    (congrFun t 2).trans (congrFun t 5).symm
  have a := apart_of_same (d.ne (by decide : (2:Fin 6) ≠ 5)) (rim_rows.mp m) p
  exact ⟨a,(factor_window a d).symm.trans h.signed_window⟩

theorem negative_rest (d : Injective u)
    (h : Patch (allEdges R) u (validRows (allEdges R)))
    (b : (validRows (allEdges R)).Nonempty) :
    ∃ f ∈ rest R u, bias R u f < 0 := by
  have r := (site_identity d h b).2
  have s := h.positive b
  by_contra k
  have x : 0 ≤ ∑ f ∈ rest R u, bias R u f :=
    Finset.sum_nonneg fun f v => le_of_not_gt (fun g => k ⟨f,v,g⟩)
  omega

end Frontier

end Xinghan.Plane
