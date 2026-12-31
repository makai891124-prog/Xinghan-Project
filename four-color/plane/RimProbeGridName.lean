import RimProbeGridRim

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

variable {n m : ℕ} {g h : ℕ → S}

lemma nearStrip.other_side (v : nearStrip R y x g n) : nearStrip R x y g n := by
  refine ⟨fun i h => ?_,v.step⟩
  obtain ⟨a,b,c⟩ := v.site i h
  exact ⟨a.symm,c,b⟩

def twoCorners (R : V → V → Prop) (x y : S) :=
  ∀ i j w : S, R x i → R y i → R x j → R y j → i ≠ j → R x w → R y w →
    w = i ∨ w = j

lemma twoCorners.of_critical (z : CriticalNet R S) (h : R x y) : twoCorners R x y := by
  intro i j w a b c d e f g
  have q := resolve_mutual (v:=i.val) (w:=j.val) (y₀:=w.val) z h ⟨a,b⟩ ⟨c,d⟩ (fun k => e (Subtype.ext k)) ⟨f,g⟩
  exact q.imp Subtype.ext Subtype.ext

theorem isolatedPair.side_lengths {q : Fin n → V} {p : Fin m → V}
    (u : Neighbours R) (s : CoversNames R S)
    (b : 3 ≤ n) (c : 3 ≤ m) (f : FullFan R x.val q) (l : FullFan R y.val p)
    (k : twoCorners R x y) (d : isolatedPair R z x y) : n % 2 = m % 2 := by
  obtain ⟨g,e,v,A,B,C,D⟩ := f.around u s d.link b
  obtain ⟨h,a,r,H,J,K,L⟩ := l.around u s (u.back _ _ d.link) c
  have i := k _ _ _ J H L K r A B
  have j := k _ _ _ J H L K r C D
  have h' := e.pairs u d a.other_side
  have t : (n-2) % 2 = (m-2) % 2 := by
    apply h'
    rcases i with i|i <;> rcases j with j|j
    · exact False.elim (v (i.trans j.symm))
    · exact .inl ⟨i,j⟩
    · exact .inr ⟨i,j⟩
    exact False.elim (v (i.trans j.symm))
  omega
end Frontier

end Xinghan.Plane
