import ThirteenStarAround

/-! 中间分量仍可翻时先保留模四的式子，另一侧本身可翻时仍有模十二。 -/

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


variable (t : StarRun P Q R j p₀ q₀)

theorem Panel.across (P : Panel G v x l f c)
    (surf : Surface (cut G v).edge x fs) (on : P.onBit j u)
    (m : CyclicFace fs u z w) : ∃ a, CyclicFace fs u a z :=
  face_of_side (P.unpinned_side surf on (cyclic_side (cyclic_next m)))

def StarRun.exceptional (fs : List (Face V)) (u : V) :=
  ∃ z w, CyclicFace fs u z w ∧ P.onBit j z ∧ (t.front z).mid.insideBC

noncomputable def StarRun.scale (fs : List (Face V)) (u : V) : Int :=
  if (t.flip.front u).mid.insideBC ∨ ¬ t.exceptional fs u then 1 else 3

noncomputable def StarRun.angle (u z : V) : Int :=
  (t.front u).dial (t.flip.front u) (t.front z) (t.flip.front z)

theorem StarRun.ring_two (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : CyclicFace fs u z w)
    (az : (P.frame z).ad) (aw : (P.frame w).ad) :
    (t.scale fs u * (t.angle u w - t.angle u z - 2)) % 12 = 0 := by
  have h := t.aligned surf len m (.inl p.1)
  have r := ViewPair.dial_two h p.2 (t.outer_now az) (t.outer_now aw)
  unfold scale angle
  split <;> omega

theorem StarRun.ring_in (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : CyclicFace fs u z w)
    (on : P.onBit j z) (aw : (P.frame w).ad) :
    (t.scale fs u * (t.angle u w - t.angle u z - 2)) % 12 = 0 := by
  have h := t.aligned surf len m (.inl p.1)
  have az := t.front_bc on
  have a := t.outer_now aw
  have e := t.flip.root_mark surf len (cyclic_next m)
    (t.blue_step p on (edges_of_cyclic surf m).1)
  unfold scale angle
  split
  · rename_i k
    have r := ViewPair.dial_in h p.2 az a e
      (k.elim Or.inr (fun no => .inl (fun z' => no ⟨_,_,m,on,z'⟩)))
    simpa only [Int.one_mul] using r
  have s := (ViewPair.aligned_inner h p.2 (ViewPair.other_cyan h.2.1 p.2 az) a e).1
  unfold ViewPair.dial unitOf
  split <;> split <;> first | omega | grind only

theorem StarRun.ring_out (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : CyclicFace fs u z w)
    (az : (P.frame z).ad) (on : P.onBit j w) :
    (t.scale fs u * (t.angle u w - t.angle u z)) % 12 = 0 := by
  have h := t.aligned surf len m (.inl p.1)
  have aw := t.front_bc on
  have a := t.outer_now az
  have e := t.root_mark surf len m p
  unfold scale angle
  split
  · rename_i k
    obtain ⟨i,n⟩ := P.across surf on (cyclic_next (cyclic_next m))
    have r := ViewPair.dial_out h p.2 a aw e
      (k.elim Or.inr (fun no => .inl (fun z' => no ⟨_,_,cyclic_next (cyclic_next n),on,z'⟩)))
    simpa only [Int.one_mul] using r
  have b := t.blue_step p on ((cut G v).symm (edges_of_cyclic surf m).2.2)
  have k := ViewPair.aligned_flip (ViewPair.aligned_rot h)
  have f := t.flip.outer_now az
  obtain ⟨y,_,r⟩ := ViewPair.aligned_full (ViewPair.aligned_rot k) b.2 f
  have s := (ViewPair.phase_bc k.2.1 (ViewPair.aligned_outer k f) b.2
    (Frame.ex_blue h.1.1 p.2) r).1 ((ViewPair.six_rotate _ _ _).trans y)
  simp only [ViewPair.dial,s]
  omega

theorem StarRun.ring_step (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : CyclicFace fs u z w) :
    (t.scale fs u * (t.angle u w - t.angle u z - 2 * unitOf (P.frame w).ad)) % 12 = 0 := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf m
  rcases P.adjacent_row t.out p.1 ((cut G v).symm da) with on|⟨ad,_⟩
  · have off : ¬ (P.frame w).ad := fun ha => (P.frame_good _).mp ha (t.out w on).1
    have az := ((P.frame_mixed ab bd da).1.resolve_left
      (fun e => (P.frame_good _).mp e (t.out _ p.1).1)).resolve_right off
    simpa [unitOf,off] using t.ring_out surf len p m az on
  simp [unitOf,ad]
  rcases P.adjacent_row t.out p.1 ab with inner|⟨outer,_⟩
  · exact t.ring_in surf len p m inner ad
  exact t.ring_two surf len p m outer ad

end Xinghan.Joint
