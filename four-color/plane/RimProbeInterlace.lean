import RimProbeChords

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {P : Fin n → Fin n → Prop}

lemma order_break (rev : ∀ ⦃i j⦄, P i j → P j i) (s : Fin n → Prop)
    (h : connect P a b) (bad : ¬ (s a ↔ s b)) :
    ∃ i j, i < j ∧ P i j ∧ connect P a i ∧ connect P a j ∧ ¬ (s i ↔ s j) := by
  induction h with
  | refl => exact (bad Iff.rfl).elim
  | @tail i j p e ih =>
    by_cases t : s a ↔ s i
    · have q := connect_trans p (connect_of_rel e)
      have m : ¬ (s i ↔ s j) := fun d => bad (t.trans d)
      rcases lt_trichotomy i j with d|d|d
      · exact ⟨i,j,d,e,p,q,m⟩
      · subst j; exact (m Iff.rfl).elim
      · exact ⟨j,i,d,rev e,q,p,fun v => m v.symm⟩
    exact ih t

/-- One edge of each of two interlaced walks suffices. -/
theorem interlace_order (rev : ∀ ⦃i j⦄, P i j → P j i)
    (none : ∀ ⦃a b c d⦄, a < b → b < c → c < d → P a c → P b d → False) :
    DiskOrder (connect P) := by
  have f := symmetric_parts rev
  refine ⟨f,?_⟩
  intro a b c d e g h m w
  by_contra no
  have sep {i j} (u : connect P a i) (v : connect P b j) : i ≠ j := by
    intro r
    subst j
    exact no (f.trans u (f.symm v))
  obtain ⟨i,j,ij,p,t,u,k⟩ := order_break rev (fun v => b < v ∧ v < d) m (by omega)
  have ib := sep t (f.refl b)
  have idn := sep t w
  have jb := sep u (f.refl b)
  have jd := sep u w
  have z : ¬ ((i < b ∧ b < j) ↔ (i < d ∧ d < j)) := by omega
  obtain ⟨r,s,rs,q,v,y,l⟩ := order_break rev (fun v => i < v ∧ v < j) w z
  have iv := sep t v
  have iy := sep t y
  have jv := sep u v
  have jy := sep u y
  rcases (show (i < r ∧ r < j ∧ j < s) ∨ (r < i ∧ i < s ∧ s < j) by omega)
    with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact none a b c p q
  · exact none a b c q p

end Frontier

end Xinghan.Plane
