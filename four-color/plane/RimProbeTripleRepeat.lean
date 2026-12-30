import RimProbeTripleTriangle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}

variable [Fintype V]

variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

variable (A₃ : ThreeTrack R x p q β N)

include A₃

theorem ThreeTrack.pair_repeat
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) (a : u₁ ≠ u₂) (b : u₁ ≠ u₃) (t : u₂ ≠ u₃)
    (l : sameInk N x (n+1) q1 u₁ u₂) (e : sameInk N x (n+1) q2 u₂ u₃) :
    sameInk N x (n+1) q3 u₁ u₂ := by
  have o : soloInk N x (n+1) u₁ := by
    intro i f
    by_contra w
    rcases other_three _ _ _ _ a b t (Ne.symm w) with rfl | rfl
    · exact a (A₃.identify h z k _ l f)
    exact a (A₃.identify h z k _ l (f.trans e.symm))
  obtain ⟨⟨i,m,v,w⟩,j,m',v',w'⟩ := A₃.both h z k c n o
  have d : ¬sameInk N x (n+1) q1 u₁ u₃ :=
    fun f => t (A₃.identify h z k _ (l.symm.trans f) e)
  have y : i = u₂ := (other_three _ _ _ _ a b t m.diff.symm).resolve_right
    (fun s => d (s ▸ v))
  subst i
  rcases other_three _ _ _ _ a b t m'.diff.symm with s|s
  · exact s ▸ v'
  subst j
  by_contra f
  exact A₃.triangle z _ m l v' (w.resolve_right f) (w'.resolve_right d) e

theorem ThreeTrack.repeat_next
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) (l : sameInk N x (n+1) q1 u₁ u₂) :
    sameInk N x (n+1) q3 u₁ u₂ := by
  by_cases a : u₁ = u₂
  · subst u₂
    exact sameInk.refl _ _ _ _ _
  obtain ⟨u,b,t⟩ := third_track _ _ a
  by_cases e : sameInk N x (n+1) q2 u₂ u
  · exact A₃.pair_repeat h z k c n a b t l e
  by_cases f : sameInk N x (n+1) q2 u₁ u
  · exact (A₃.pair_repeat h z k c n (Ne.symm a) t b l.symm f).symm
  have y : soloInk N x (n+1) u₁ := by
    intro i r
    by_contra w
    rcases other_three _ _ _ _ a b t (Ne.symm w) with rfl | rfl
    · exact a (A₃.identify h z k _ l r)
    exact f r
  have y' : soloInk N x (n+1) u₂ := by
    intro i r
    by_contra w
    rcases other_three _ _ _ _ (Ne.symm a) t b (Ne.symm w) with rfl | rfl
    · exact a (A₃.identify h z k _ l r.symm)
    exact e r
  obtain ⟨i,m,g,_⟩ := (A₃.both h z k c n y).2
  obtain ⟨j,p,d,_⟩ := (A₃.both h z k c n y').2
  rcases other_three _ _ _ _ a b t m.diff.symm with s|s
  · exact s ▸ g
  rcases other_three _ _ _ _ (Ne.symm a) t b p.diff.symm with r|r
  · exact (show sameInk N x (n+1) q3 u₂ u₁ from r ▸ d).symm
  subst i
  subst j
  exact g.trans d.symm
end Frontier

end Xinghan.Plane
