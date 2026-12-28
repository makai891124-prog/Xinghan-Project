import FourteenFiveProbesTwo

/-! 所有内部实现共用五个对角位置。逐份计算多于一处的复用次数，得到恰为零或一的贡献。 -/

namespace Xinghan.Joint.FiveProbes

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}

open Probes (character weighted coefficient)
open TriangleMass (tight number)
open Chambers (net)
open AdjacencySum (presents)
variable {B : (V → Bool) → (V → Bool) → Int}

open Chambers (tri)
open Xinghan.Shadow (next atSeat Merge)
open Xinghan.Fixed (Wheel Good pos)
open PairReading (sample together)
variable {o : Seat} {g₁ : V → Color}


noncomputable def gain (E : List (Edge V)) (Y : Seat → V) (p q : V → Bool) :=
  (five (hits Y (label p q)) - 1) * mark (proper E p q)

noncomputable def exits (l : List V) (E : List (Edge V)) (Y : Seat → V) :=
  acc (switchCube l) (fun p => acc (switchCube l) fun q => gain E Y p q)

theorem nonneg (w : Wheel G v Y) (j : presents (cut G v) E) (p q : V → Bool) :
    0 ≤ gain E Y p q := by
  by_cases h : proper E p q
  · exact Int.mul_nonneg (recover w ((AdjacencySum.proper_iff j).mp h)).1 (marked _)
  · simp [gain,mark,h]

theorem positive_iff (w : Wheel G v Y) (j : presents (cut G v) E) (a : Supports (cut G v) l) :
    0 < exits l E Y ↔ DoubleUse G v := by
  unfold exits
  rw [SignedSum.positive (fun p _ => SignedSum.nn fun q _ => nonneg w j p q)]
  constructor
  · rintro ⟨p,_,b⟩
    obtain ⟨q,_,u⟩ := (SignedSum.positive fun q _ => nonneg w j p q).mp b
    by_cases h : proper E p q
    · apply (recover w ((AdjacencySum.proper_iff j).mp h)).2.2
      simpa [gain,mark,h] using u
    · simp [gain,mark,h] at u
  · intro h
    obtain ⟨g,k⟩ := (double_iff w.rim rfl).mp h
    obtain ⟨p,m,b⟩ := cube_matches l fun x => (g x).1
    obtain ⟨q,n,c⟩ := cube_matches l fun x => (g x).2
    have r (x) (i : x ∈ l) : label p q x = g x := Prod.ext (b x i) (c x i)
    have f : proper E p q := by
      intro x y e
      have u := (j x y).mp (.inl e)
      obtain ⟨i,t⟩ := a.2 _ _ u
      rw [r x i,r y t]
      exact k x y u.1
    have u (o) : label p q (Y o) = g (Y o) := r _ (a.2 _ _ (w.edge o)).1
    have eq : hits Y (label p q) = hits Y g := by funext i; simp only [hits,u]
    refine ⟨p,m,(SignedSum.positive fun q _ => nonneg w j p q).mpr ⟨q,n,?_⟩⟩
    simp [gain,eq,two w k,mark,f]

end Xinghan.Joint.FiveProbes
