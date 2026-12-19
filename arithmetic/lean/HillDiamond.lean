import HillThreshold

namespace Xinghan.Hill
open PrimeStep PeakDescent Finset
open scoped Classical

variable {m a u v : ℕ}

/-- Exact membership of a child at the first height where two distinct
children could both belong to the same basin. -/
def Back (m a u : ℕ) := u=m ∨ u=a+3 ∧ Ray (a+3) a

theorem Rise.boundary (ha : Rise m a) (hm : 2 < m) (e : Ray (a+6) u) :
    Drain u m ↔ Back m a u := by
  have h₁ := ha.edge.1
  have h₂ := e.1
  have pr : ¬ Ray u m := by
    intro w
    have p := ha.edge.2.1.eq_two_or_odd.resolve_left (by omega)
    have q := e.2.1.eq_two_or_odd.resolve_left (by omega)
    have p' := w.2.1.eq_two_or_odd.resolve_left (by omega)
    omega
  constructor
  · intro d
    cases d with
    | stop => exact .inl rfl
    | @cons _ z _ f g =>
      have h := (ray_iff (hm.trans_le ((drains_le g).trans f.lt.le))).mpr f
      have := h.1
      rcases ha.floor hm g with r|r
      · exact (pr (r ▸ h)).elim
      · exact .inr ⟨by omega,by rwa [show a+3=u by omega,show a=z by omega]⟩
  · rintro (rfl|⟨rfl,h⟩)
    · exact .stop _
    · exact .cons ((ray_iff (by omega)).mp h)
        (.cons ((ray_iff (by omega)).mp ha.edge) (.stop m))

theorem Rise.exit_six (ha : Rise m a) (hm : 2 < m) :
    Exit m (a+6) ↔ ∃ u v, Ray (a+6) u ∧ Ray (a+6) v ∧ Back m a u ∧ ¬Back m a v := by
  simp only [Exit, ← ray_iff (show 2 < a+6 by omega)]
  exact exists_congr fun u => exists_congr fun v =>
    and_congr_right fun e => and_congr_right fun f =>
      and_congr (ha.boundary hm e) (not_congr (ha.boundary hm f))

def Both (m r : ℕ) := ∃ u v, Ray r u ∧ Ray r v ∧ u ≠ v ∧ Drain u m ∧ Drain v m

theorem Rise.two_back (ha : Rise m a) (hm : 2 < m) :
    Both m (a+6) ↔ Ray (a+6) m ∧ Ray (a+6) (a+3) ∧ Ray (a+3) a := by
  constructor
  · rintro ⟨u,v,e,f,h,d,c⟩
    rcases (ha.boundary hm e).mp d with rfl|⟨rfl,g⟩ <;>
      rcases (ha.boundary hm f).mp c with rfl|⟨rfl,k⟩
    · exact (h rfl).elim
    · exact ⟨e,f,k⟩
    · exact ⟨f,e,g⟩
    · exact (h rfl).elim
  · rintro ⟨e,f,g⟩
    exact ⟨m,a+3,e,f,by have := ha.edge.1; omega,
      .stop m,(ha.boundary hm f).mpr (.inr ⟨rfl,g⟩)⟩

theorem Rise.no_two (ha : Rise m a) (hm : 2 < m) {r : ℕ} (h : r < a+6) :
    ¬Both m r := by
  rintro ⟨_,_,e,f,b,d,c⟩
  exact b (ha.unique hm h e f d c)

/-- Sharpness for true prime rays. The test vertex 9 is not an
exception to binary Goldbach. -/
theorem sharp : Rise 9 14 ∧ Both 9 20 ∧ Split 9 := by
  have ha : Rise 9 (9+5) := by
    apply (rise_offset 9 5).mpr
    refine ⟨by norm_num [Offset],?_⟩
    intro p hp
    interval_cases p <;> norm_num [Offset]
  refine ⟨ha,(ha.two_back (by decide)).mpr ?_,?_⟩
  · norm_num [Ray]
  · exact (split_iff (by decide)).mpr ⟨2,(ray_iff (by decide)).mp (by norm_num [Ray])⟩

end Xinghan.Hill
