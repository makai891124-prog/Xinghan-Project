import RimProbeGridEcho

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

/-- In this case a single read determines the whole refill. -/
theorem closestSolo.binary_fill (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (h : twoOutside z t) (b : soloPaint R l x y)
    (f : respectsFixed z t l) : l = z ∨ l = t := by
  rcases p.no_third m a b f with k|k
  · left
    funext i
    by_cases r : z i = t i
    · exact (f i r).symm
    have d : t i ≠ l i := p.swap.decode a.symm b f.swap (fun s => a (k.symm.trans s.symm)) (Ne.symm r)
    have u := p.inside m a h b f r
    have v := p.inside m a h p.fst (fun _ _ => rfl) r
    have w := p.inside m a h p.snd (fun _ e => e) r
    grind
  right
  funext i
  by_cases r : z i = t i
  · exact (f.swap i r.symm).symm
  have d : z i ≠ l i := p.decode a b f (fun s => a (s.trans k)) r
  have u := p.inside m a h b f r
  have v := p.inside m a h p.fst (fun _ _ => rfl) r
  have w := p.inside m a h p.snd (fun _ e => e) r
  grind
end Frontier

end Xinghan.Plane
