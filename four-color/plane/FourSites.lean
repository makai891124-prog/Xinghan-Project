import SingleSector

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

open Fin.CommRing
variable {E J : Finset (V × V)} {i a b c d : V}

def fourSites (a b c d : V) (g : V → Fin 2) := g a + g b + g c + g d

lemma sites_linear (a b c d : V) : linearBit (fourSites a b c d) := by
  intro g h
  dsimp only [fourSites]
  ac_rfl

def secondColumn (f : V → Hue) (j : V) := bitValue (f j).2

lemma rows_swap (E J : Finset (V × V)) (p : unlike E f) (q : joined J f) :
    unlike E (Prod.swap ∘ f) ∧ joined J (Prod.swap ∘ f) :=
  ⟨fun _ m => fun t => p _ m (congrArg Prod.swap t),fun _ m => congrArg Prod.swap (q _ m)⟩

lemma colour_pair {a b : Hue}
    (l : bitValue a.1 + bitValue b.1 = 0)
    (r : bitValue a.2 + bitValue b.2 = 0) : a = b := by
  have q : ∀ v w, bitValue v + bitValue w = 0 → v = w := by decide
  exact Prod.ext (q _ _ l) (q _ _ r)

lemma coloured_four (g : Hue → Fin 2) (p : ∑ u, g u = 0)
    {a b c d : Hue} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    g a + g b + g c + g d = 0 := by
  have v : ({a,b,c,d} : Finset Hue) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have e : (Finset.univ : Finset Hue).card = 4 := by decide
    simp [e,ab,ac,ad,bc,bd,cd]
  rw [←v] at p
  simp only [Finset.sum_insert (by simp [ab,ac,ad] : a ∉ ({b,c,d} : Finset Hue)),
    Finset.sum_insert (by simp [bc,bd] : b ∉ ({c,d} : Finset Hue)),
    Finset.sum_insert (by simp [cd] : c ∉ ({d} : Finset Hue)),Finset.sum_singleton] at p
  simpa only [add_assoc] using p

lemma even_first : (∑ u : Hue, bitValue u.1) = 0 := by decide

lemma column_clash {g : V → Hue}
    (m : g a ≠ g c) (n : g a ≠ g d)
    (p : fourSites a b c d (readFirst g) = 0)
    (q : fourSites a b c d (secondColumn g) = 0) :
    g b ≠ g c ∧ g d ≠ g b := by
  have r : ∀ u v w : Fin 2, u + v + v + w = 0 → u + w = 0 := by decide
  have s : ∀ u v w : Fin 2, u + w + v + w = 0 → u + v = 0 := by decide
  unfold fourSites readFirst secondColumn at *
  constructor
  · intro e
    rw [e] at p q
    exact n (colour_pair (r _ _ _ p) (r _ _ _ q))
  · intro e
    rw [e] at p q
    exact m (colour_pair (s _ _ _ p) (s _ _ _ q))

end Xinghan.Plane
