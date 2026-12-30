import RimProbeSpotPass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

lemma avoids.flip (e : avoids x w v) : avoids w x v := ⟨e.2,e.1⟩

variable [Fintype V]

theorem FullFan.two_tags_match (h : FullFan R x p) (z : CriticalNet R S)
    (k : FullFan R (p 2) u) (a : u 0 = x) (b : u 1 = p 1) (c : u 5 = p 3) :
    (twoTags (holes R x) (p 1) (p 3) (u 2) (u 4)).card =
    (twoTags (holes R (p 2)) (u 1) (u 5) (u 2) (u 4)).card := by
  have o (i : Fin 6) (d : i ≠ 0) : avoids x (p 2) (u i) :=
    ⟨fun e => d (k.inj (e.trans a.symm)),(z.simple.diff _ _ (k.spoke i)).symm⟩
  have l : avoids x (p 2) (p 1) := b ▸ o 1 (by decide)
  have r : avoids x (p 2) (p 3) := c ▸ o 5 (by decide)
  have y := o 2 (by decide)
  have w := o 4 (by decide)
  have t : ∀ f ∈ twoTags (holes R (p 2)) (u 1) (u 5) (u 2) (u 4),
      soleAt (asGraph z.simple) (p 2) x f := by
    intro f m
    rw [← a]
    exact k.nest_only z m
  rw [b,c] at t ⊢
  exact le_antisymm (tags_pass z (h.spoke 2) l r y w (fun _ m => h.spot_only z m))
    (tags_pass z (z.simple.back _ _ (h.spoke 2)) l.flip r.flip y.flip w.flip t)

theorem FullFan.nested_measure (h : FullFan R x p) (z : CriticalNet R S)
    (k : FullFan R (p 2) u) (a : u 0 = x) (b : u 1 = p 1) (c : u 5 = p 3) :
    ((twoTags (holes R x) (p 1) (p 3) (u 2) (u 4)).card : ℤ) =
      24 * weightAt u (holes R (p 2)) nestCode := by
  rw [h.two_tags_match z k a b c]
  exact (k.six_holes z).tag_nest

end Frontier

end Xinghan.Plane
