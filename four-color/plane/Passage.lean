import Tight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


variable {c : D → Fifth} {p : D → ℤ} {x y : D} [Finite D]

lemma direct_slope (h : G.Plain) (hc : Five G c) (hi : Increasing G c p)
    (l : Direct G c x y) : p x - (c x).val ≤ p y - (c y).val := by
  cases l with
  | turn => rw [hi.1,hc.same]
  | back => rw [hi.1,hc.same]
  | cross _ t =>
    rcases t with ⟨_,f⟩|⟨a,b⟩
    · have e := hi.2 x (by omega)
      omega
    · have e := hi.2 (G.edge x)
      rw [G.plain_eq h] at e
      rw [a,b] at e ⊢
      have q := e (by decide)
      omega

theorem passage_rise (h : G.Plain) (hc : Five G c) (hi : Increasing G c p)
    (a : Passage G c x y) : p x < p y := by
  have slope {i j : D} (t : connect (Direct G c) i j) :
      p i - (c i).val ≤ p j - (c j).val := by
    induction t with
    | refl => exact le_rfl
    | tail _ l ih => exact ih.trans (direct_slope h hc hi l)
  obtain ⟨hx,hy,ha,hb,t⟩ := a
  have lower := hi.2 x (by rw [hx,ha];decide)
  have upper := hi.2 y (by rw [hy,hb];decide)
  have mid := slope t
  rw [ha,hb] at mid
  omega

theorem fixed_zero (h : G.Plain) (hc : Five G c)
    (alone : ∀ x y, c x = 0 → c y = 0 → G.cface x y) :
    Nonpositive (minty G c) ↔ ∀ x y, ¬ Passage G c x y := by
  constructor
  · intro t x y a
    obtain ⟨p,hi⟩ := (minty_iff h hc).mp t
    have hp := passage_rise h hc hi a
    have e : p y = p x := by
      have reach := alone x y a.1 a.2.1
      clear hp a
      induction reach with
      | refl => rfl
      | tail _ l ih =>
        rw [←l,hi.1]
        exact ih
    omega
  · exact no_pass_minty h hc

end Xinghan.Plane
