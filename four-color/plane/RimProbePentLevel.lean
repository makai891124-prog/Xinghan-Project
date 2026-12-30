import RimProbeSoloCertificate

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
variable {p₁ p₂ : Fin 5 → V}

variable [Fintype V]

def pentLevel (L : V → V → Prop) (p : Fin 5 → V) (i : Fin 5) : ℤ :=
  oneMark L p i + pairMark L p (i+1) + pairMark L p (i+3)

def pentExit (L : V → V → Prop) (p : Fin 5 → V) : ℤ := ∑ i, pairMark L p i

def pentBlock (L : V → V → Prop) (p : Fin 5 → V) : ℤ := ∑ i, oneMark L p i

/-- A second conserved quantity, in the coordinates which recover a
    single-mark count from the two double-mark counts disjoint from it. -/
theorem FiveCap.level_constant (h : FiveCap L Q S x p) (i j : Fin 5) :
    pentLevel L p i = pentLevel L p j := by
  have step (s : Fin 5) : pentLevel L p s = pentLevel L p (nxt s) := by
    have a := h.transfer (s+1)
    have b := h.transfer (s+3)
    have m : ∀ u : Fin 5, u+1+1 = u+2 ∧ u+1+2 = u+3 ∧ u+1+3 = u+4 ∧
        u+3+1 = u+4 ∧ u+3+2 = u := by decide
    obtain ⟨e,f,g,k,t⟩ := m s
    unfold pentLevel nxt
    rw [e,g]
    rw [e,f] at a
    rw [k,t] at b
    omega
  have all (s) (a : pentLevel L p i = pentLevel L p s) := a.trans (step s)
  rcases around_five i j with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact step _
  · exact all _ (step _)
  · exact all _ (all _ (step _))
  exact all _ (all _ (all _ (step _)))

lemma shift_five_mass (a : Fin 5 → ℤ) (s : Fin 5) : ∑ i, a (i+s) = ∑ i, a i :=
  Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

theorem FiveCap.level_mass (h : FiveCap L Q S x p) (i : Fin 5) :
    5 * pentLevel L p i = 2 * pentExit L p + pentBlock L p := by
  have e : ∑ _j : Fin 5, pentLevel L p i = ∑ j, pentLevel L p j :=
    Finset.sum_congr rfl fun j _ => h.level_constant i j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  conv_rhs at e => unfold pentLevel
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    shift_five_mass (pairMark L p) 1,shift_five_mass (pairMark L p) 3] at e
  unfold pentExit pentBlock
  omega

end Frontier

end Xinghan.Plane
