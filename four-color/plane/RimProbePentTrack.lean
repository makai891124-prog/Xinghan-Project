import RimProbePentPaint

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}

def goodWord (h : Fin 5 → Hue) := ∀ i, h i ≠ h (nxt i)

def spot (h : Fin 5 → Hue) (s : Fin 5) := h (nxt s) = h (nxt (nxt (nxt s)))

lemma FiveBand.good (h : FiveBand L p) (a : Kempe.Proper L f) :
    goodWord (f ∘ p) := fun i => a (h.around i)

lemma spots_complete (u : goodWord a₀) (v : goodWord b₀)
    (d : ∀ i, spot a₀ i ↔ spot b₀ i) (i j : Fin 5) :
    a₀ i = a₀ j ↔ b₀ i = b₀ j := by
  have h (k) : a₀ k = a₀ (nxt (nxt k)) ↔ b₀ k = b₀ (nxt (nxt k)) := by
    simpa only [spot,nxt_cycle] using d (nxt (nxt (nxt (nxt k))))
  rcases around_five i j with rfl|rfl|rfl|rfl|rfl
  · exact iff_of_true rfl rfl
  · exact iff_of_false (u _) (v _)
  · exact h _
  · simpa only [nxt_cycle] using (eq_comm.trans ((h (nxt (nxt (nxt i)))).trans eq_comm))
  simpa only [nxt_cycle] using iff_of_false (u (nxt (nxt (nxt (nxt i))))).symm
    (v (nxt (nxt (nxt (nxt i))))).symm

lemma spot_excludes (h : goodWord a₀) (d : spot a₀ s) : ¬spot a₀ (nxt (nxt s)) := by
  intro e
  simp only [spot,nxt_cycle] at d e
  exact h s (d.trans e).symm

def traceAt (L : V → V → Prop) (p : Fin 5 → V) (D : Fin 5 → Prop) :=
  ∃ f : V → Hue, Kempe.Proper L f ∧ ∀ i, spot (f ∘ p) i ↔ D i

def twoSpots (s : Fin 5) (i : Fin 5) := i = s ∨ i = nxt s
def twinTrace (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) :=
  traceAt L p (twoSpots s)

def loneTrace (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) :=
  traceAt L p (fun i => i = s)

theorem matching_trace (h : FiveBand L p) (v : FiveBand Q p)
    (a : traceAt L p D) (b : traceAt Q p D) :
    ∃ f g, Kempe.Proper L f ∧ Kempe.Proper Q g ∧ agreeOn (pentSet p) f g := by
  obtain ⟨f,r,m⟩ := a
  obtain ⟨g,t,k⟩ := b
  refine ⟨f,g,r,t,?_⟩
  intro i u j w
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp u
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp w
  exact spots_complete (h.good r) (v.good t) (fun i => (m i).trans (k i).symm) a b

end Frontier

end Xinghan.Plane
