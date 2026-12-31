import RimProbeGridPair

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

def nearEnds (R : V → V → Prop) (x y i : S) :=
  (R x i ∨ R y i) ∧ i ≠ x ∧ i ≠ y

def seesTwo (R : V → V → Prop) (x y i : S) :=
  ∃ j k, nearEnds R x y j ∧ nearEnds R x y k ∧ R j k ∧ R i j ∧ R i k

theorem isolatedPair.ring (m : Neighbours R) (u : isolatedPair R z x y)
    (f : nearEnds R x y i) : z x ≠ z i ∧ z y ≠ z i := by
  have r := (arcPorts.proper m).mp u.legal
  rcases f with ⟨a|a,h,d⟩
  · exact ⟨r _ _ a,fun k => d (u.left i a k)⟩
  exact ⟨fun k => h (u.right i a k),r _ _ a⟩

lemma hue_in_four {a b c d : Hue}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (r : Hue) :
    r = a ∨ r = b ∨ r = c ∨ r = d := by
  have t := Finset.card_le_univ (insert r ({a,b,c,d} : Finset Hue))
  rw [hueSize] at t
  by_contra! g
  simp [g.1,g.2.1,g.2.2.1,g.2.2.2,ab,ac,ad,bc,bd,cd] at t

end Frontier

end Xinghan.Plane
