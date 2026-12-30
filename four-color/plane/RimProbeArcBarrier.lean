import RimProbeFifteen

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

/-- An actual, already colourable graph with a failed alternating request
    and exactly balanced counts for the other three requests. -/
structure ArcBarrier (L : V → V → Prop) (K : Finset V) (p : Fin 5 → V)
    (k : ℕ) [Fintype V] : Prop where
  simple : Neighbours L
  plane : Drawn L
  names : CoversNames L K
  connected : robustFive L K
  large : k ≤ (friends L K (p 0)).card
  arc : FourArc L (p 0) (p 1) (p 2) (p 3) (p 4)
  live : ∃ f : V → Hue, Kempe.Proper L f
  missing : ¬alternating L (p 1) (p 2) (p 3) (p 4)
  balanced : evenArc L p

def ArcFree (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (L : V → V → Prop) (K : Finset V) (p : Fin 5 → V),
    ¬ArcBarrier L K p k

theorem free_of_extension {k : ℕ} (h : ArcExtension k) : ArcFree k := by
  intro V _ L K p t
  exact t.missing (h _ _ _ _ _ _ _ t.simple t.plane t.names t.connected t.large t.arc t.live)

variable [Fintype V]

theorem FullFan.barrier (z : MaximalNet R S) (h : FullFan R x p)
    (d : clearFlanks R S p) {n : ℕ} (m : n ≤ (friends R S (p 0)).card + 1) :
    ArcBarrier (contractAt R x (p 0)) (S.erase x) p n := by
  have t := z.toCriticalNet
  have e := h.spoke 0
  exact ⟨quotient_undirected z.simple _,collapse_edge z.drawn e (z.simple.diff _ _ e),
    contraction_names t e,h.clear z d,m.trans (h.raised t),h.arc t,
    contraction_paint t e,fun q => z.failure (fork_restore z.simple h q),(h.fifteen t).first⟩

theorem MaximalNet.isolated_barriers (z : MaximalNet R S) (h : FullFan R x p)
    (d : ¬besideFive R S x) :
    (∀ s, ArcBarrier (contractAt R x (p s)) (S.erase x) (ringShift p s) 7) ∧
      (∃ s, ArcBarrier (contractAt R x (p s)) (S.erase x) (ringShift p s) 8) ∧
      equalMarks R x p := by
  have m := (z.names _ _ (h.spoke 0)).1
  have a : x ∈ degreeFive R S := Finset.mem_filter.mpr ⟨m,h.card z.toCriticalNet⟩
  have b (s : Fin 5) (k : ℕ) (e : k ≤ (friends R S (p s)).card + 1) :
      ArcBarrier (contractAt R x (p s)) (S.erase x) (ringShift p s) k := by
    have g (i) : ringShift p s i ∉ degreeFive R S :=
      fun t => d ⟨_,t,h.spoke (s+i)⟩
    have u := (h.rotate_five s).barrier z ⟨g _,g _⟩
      (n:=k) (by rw [ringShift,add_zero];exact e)
    rwa [show ringShift p s 0 = p s by rw [ringShift,add_zero]] at u
  refine ⟨fun s => b s _ (Nat.succ_le_succ (away_low z.toCriticalNet d (h.spoke s))),?_,
    h.fifteen z.toCriticalNet⟩
  obtain ⟨v,r,c⟩ := z.five_exception a
  have u := away_low z.toCriticalNet d r
  obtain ⟨s,rfl⟩ := h.full _ r
  exact ⟨s,b s 8 (by omega)⟩

end Frontier

end Xinghan.Plane
