import RimProbeRadial

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

lemma FullFan.six_shared (h : FullFan R x u) (z : CriticalNet R S) (s : Fin 6) :
    Shared (asGraph z.simple) x (u s) (u (s-1)) (u (s+1)) :=
  ⟨h.spoke _,h.spoke _,h.spoke _,z.simple.back _ _ (h.prev_six _),h.next_six _⟩

lemma FullFan.spoke_five (h : FullFan R x u) (z : CriticalNet R S)
    (a : (friends R S (u s)).card = 5) : u s ∈ degreeFive R S :=
  Finset.mem_filter.mpr ⟨(z.names _ _ (h.spoke s)).2,a⟩

variable [Fintype V]

theorem FullFan.radial_five (h : FullFan R x u) (z : CriticalNet R S)
    (a : (friends R S (u s)).card = 5) :
    ((holes R (u s)).card : ℤ) = 120 * radial u (holes R x) s := by
  have m := h.six_shared z s
  have q := fifth_weight z (h.spoke_five z a) (flip_shared m)
    (h.inj.ne ((show ∀ i : Fin 6, i-1 ≠ i+1 by decide) s))
  rw [every_hole z,← common_weight m] at q
  have p := h.radial_count z s
  omega

theorem FullFan.radial_tie (h : FullFan R x u) (z : CriticalNet R S)
    (a : (friends R S (u s)).card = 5) (b : (friends R S (u r)).card = 5)
    (e : R (u s) (u r)) :
    radial u (holes R x) s = radial u (holes R x) r := by
  have p := h.radial_five z a
  have q := h.radial_five z b
  have m := coupled_five z (h.spoke_five z a) (h.spoke_five z b) e
  rw [every_hole z,every_hole z] at m
  omega

end Frontier

end Xinghan.Plane
