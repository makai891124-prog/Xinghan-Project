import ThirteenFanArithmetic

/-! 每一个物理位置都用同一组行上的读数，首帧与第七帧可来自不同的行。 -/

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


theorem StarRun.left_a (on : P.onBit j u) (r : P.constant_neighbor u a A) :
    (run.front a).now.la := by
  change (P.part run.ι a).la
  refine ⟨⟨fun _ => false,r.2 _⟩,?_,P.touches_out run.out on r.1⟩
  rintro ⟨η,h⟩
  exact nomatch P.chart.separate ((r.2 _).symm.trans h)

theorem StarRun.left_d (on : P.onBit j u) (r : P.constant_neighbor u d D) :
    (run.front d).now.ld := by
  change (P.part run.ι d).ld
  refine ⟨⟨fun _ => false,r.2 _⟩,?_,P.touches_out run.out on r.1⟩
  rintro ⟨η,h⟩
  exact nomatch P.chart.separate ((r.2 _).symm.trans h)

theorem StarRun.read_a (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (len : (P.star j fs).length = 12)
    (o : run.site fs u) (r : P.constant_neighbor u a A) (flag : σ j = p₀) :
    run.slope u a % 2 = 0 ∧ ReadA (run.slope u a) (isA (P.history σ a 1)) := by
  obtain ⟨η,rfl⟩ := (run.h σ).mp flag
  have now := run.left_a o.1.1 r
  have ad := P.fixed_outer r (.inl rfl)
  have k := run.from_a o r.1 now
  refine ⟨by omega,?_,?_⟩
  · intro z
    rw [run.before_c o now ⟨r.1,ad,by omega⟩ η]
    rfl
  intro z
  obtain ⟨_,m⟩ := edge_seen surf links o.2.1 ((cut G v).symm r.1) o.1.1
  rw [run.earlier surf len o m ad now (by omega) η]
  rfl

theorem StarRun.read_d (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (len : (P.star j fs).length = 12)
    (o : run.site fs u) (r : P.constant_neighbor u d D) (η : Bits G v x l c') :
    ReadD (run.slope u d) (isA (P.history (run.ι η) d 7)) := by
  have now := run.left_d o.1.1 r
  have ad := P.fixed_outer r (.inr rfl)
  have k := run.from_d o r.1 now
  constructor
  · intro z
    rw [run.after_b o now ⟨r.1,ad,by omega⟩ η]
    rfl
  intro z
  obtain ⟨_,m⟩ := edge_seen surf links o.2.1 ((cut G v).symm r.1) o.1.1
  obtain ⟨_,l⟩ := P.across surf o.1.1 m
  rw [run.later surf len o l ad now (by omega) η]
  rfl

end Xinghan.Joint
