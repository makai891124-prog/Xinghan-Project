import ThirteenFanProgress

/-! 六格合读。允许 A、D 两类格从各自所需的实际行读取。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}

variable (run : StarRun P Q R j p₀ q₀)
variable {η : Bits G v x l c'} {ξ : Bits G v x l c''}


theorem StarRun.combine_read (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (len : (P.star j fs).length = 12)
    (o : run.site fs u) (k : P.fixedSix u z y d a w b e)
    (flag : σ j = p₀) {s : Int} (order : run.progress s u y d a w b e)
    (sep : TwoInks D (P.history σ a 1) (P.history σ b 1))
    (opp : TwoInks B (P.history (run.ι η) w 7) (P.history (run.ι η) d 7)) :
    SixRead (run.slope u y) s
      (isA (P.history σ y 1)) (isA (P.history σ a 1)) (isA (P.history σ b 1))
      (isA (P.history (run.ι η) e 7)) (isA (P.history (run.ι η) w 7))
      (isA (P.history (run.ι η) d 7)) := by
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := order
  obtain ⟨even,y'⟩ := run.read_a surf links len o k.yA flag
  have a' := (run.read_a surf links len o k.aA flag).2
  have b' := (run.read_a surf links len o k.bA flag).2
  have e' := run.read_d surf links len o k.eD η
  have w' := run.read_d surf links len o k.wD η
  have d' := run.read_d surf links len o k.dD η
  exact ⟨even,sep.complement (by decide),(Int.add_comm _ _).trans (opp.complement (by decide)),
    y',d'.move (by omega),a'.move (by omega),w'.move (by omega),
    b'.move (by omega),e'.move (by omega)⟩

end Xinghan.Joint
