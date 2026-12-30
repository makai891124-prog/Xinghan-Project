import RimProbeSixLinks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

variable [Fintype V]

theorem FullFan.saturated (h : FullFan R x u) (z : CriticalNet R S)
    (g : ∀ f ∈ T, Kempe.Proper (omitAt R x) f) (b : Stable (omitAt R x) T) :
    Saturated (allEdges (omitAt R x)) u T := by
  refine ⟨fun s => apex_disk z.simple z.drawn (h.rotate_six s).toApexRim
    (fun _ _ e => e.2.2) (fun _ _ e => ⟨e.1,e.2.1⟩),any_union ?_,
    fun _ m => h.near_six z.simple (g _ m),fun σ _ m => b _ m _ (.inr ⟨σ,rfl⟩),
    fun _ m => h.all_six z (g _ m)⟩
  intro c l m i
  rw [single_switch_eq]
  exact b _ m _ (.inl ⟨c,i,rfl⟩)

abbrev holes (R : V → V → Prop) (x : V) := validRows (allEdges (omitAt R x))

theorem FullFan.six_holes (h : FullFan R x u) (z : CriticalNet R S) :
    Saturated (allEdges (omitAt R x)) u (holes R x) :=
  h.saturated z (fun _ m => rim_rows.mp m) (table_stable _)

/-- All identities also hold separately in the orbit of *any* initial painting. -/
theorem FullFan.six_sector (h : FullFan R x u) (z : CriticalNet R S)
    (a : Kempe.Proper (omitAt R x) f) :
    Saturated (allEdges (omitAt R x)) u (sector (omitAt R x) f) :=
  h.saturated z (fun _ m => turns_keep a (sector_mem.mp m)) (sector_stable _ _)

omit [Fintype V] in
lemma six_pos {t : Six} :
    0 < weightAt u T t ↔ ∃ f ∈ T, f ∘ u = t := by
  unfold weightAt
  rw [Int.natCast_pos,Finset.card_pos]
  simp only [Finset.Nonempty,Finset.mem_filter]

def navigable (L : V → V → Prop) (u : Fin 6 → V) (f : V → Hue) (t : Six) :=
  ∃ g, connect (inkStep L) f g ∧ g ∘ u = t

lemma six_orbit_pos :
    0 < weightAt u (sector L f) t ↔ navigable L u f t := by
  rw [six_pos]
  simp only [navigable,sector_mem]

end Frontier

end Xinghan.Plane
