import ThirteenTwoRoots

/-! 同一张有向面不能给两个分支同时贡献同号单位。 -/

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

def Frame.exitOrder (k l m : Frame) :=
  ((k.la ∧ l.ld) ∨ (k.la ∧ l.lc) ∨ (k.lc ∧ l.ld)) ∧ m.b

def Frame.exitCyclic (k l m : Frame) :=
  k.exitOrder l m ∨ l.exitOrder m k ∨ m.exitOrder k l

def Frame.exchanged (k l : Frame) :=
  k.good ∧ ¬(k.b ∧ k.c) ∧ (k.a ↔ l.a) ∧ (k.b ↔ l.c) ∧ (k.c ↔ l.b) ∧ (k.d ↔ l.d)

theorem Frame.order_exclusive {k l m u v w : Frame}
    (a : k.exchanged u) (b : l.exchanged v) (c : m.exchanged w) (z : k.exitCyclic l m) :
    ¬u.exitCyclic v w := by
  simp only [exitCyclic,exitOrder,exchanged,la,lc,ld,good,ad,bc] at *
  grind only

theorem Panel.same_part {β : Type} {ρ : β → Bits G v x l c} (P : Panel G v x l f c)
    (a : V) (h : P.rowSet j p₀ φ) (k : P.rowSet j p₀ ρ) :
    P.part φ a = P.part ρ a := by
  have get (z : Ink) : (∃ i, P.start (φ i) a = f z) ↔ ∃ i, P.start (ρ i) a = f z := by
    constructor
    · rintro ⟨i,m⟩
      obtain ⟨i',t⟩ := (k _).mp (P.row_eq h i)
      exact ⟨i',by rw [t]; exact m⟩
    · rintro ⟨i,m⟩
      obtain ⟨i',t⟩ := (h _).mp (P.row_eq k i)
      exact ⟨i',by rw [t]; exact m⟩
  exact Frame.expand ⟨get A,get B,get C,get D,Iff.rfl⟩

theorem Panel.interchange (P : Panel G v x l f c)
    (out : P.outBC j) (ne : p₀ ≠ q₀) (h : P.rowSet j p₀ ι)
    (k : P.rowSet j q₀ κ) (h' : P.rowSet j q₀ ι')
    (m : P.nearBit j a) : (P.part ι a).exchanged (P.part ι' a) := by
  have t : P.cutPair j ι κ := ⟨out,p₀,q₀,ne,h,k⟩
  obtain ⟨g,_,r⟩ := P.near_shape P t m
  have eq := congrArg ViewPair.mid r
  rw [← P.same_part a k h']
  change Frame.mk (P.part ι a).a (P.part ι a).c (P.part ι a).b
    (P.part ι a).d (P.part ι a).side = P.part κ a at eq
  rw [← eq]
  exact ⟨g.1,g.2.2.2,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem Panel.ended_order (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (m : P.ended Q j φ a b d) :
    (P.part φ a).exitOrder (P.part φ b) (P.part φ d) := by
  refine ⟨?_,m.1.1.1⟩
  rcases m.1.2.1 with ⟨h,u|u⟩|⟨h|h,u⟩
  · exact .inl ⟨h.1,u.1⟩
  · exact .inr (.inl ⟨h.1,u.1⟩)
  · exact .inl ⟨h.1,u.1⟩
  · exact .inr (.inr ⟨h.1,u.1⟩)

theorem Panel.sink_order (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (m : P.sink Q j φ a b d) :
    (P.part φ a).exitCyclic (P.part φ b) (P.part φ d) :=
  m.imp (P.ended_order Q) (Or.imp (P.ended_order Q) (P.ended_order Q))

theorem Panel.no_same_sign (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'')
    (out : P.outBC j) (ne : p₀ ≠ q₀) (h : P.rowSet j p₀ ι)
    (k : P.rowSet j q₀ κ) (h' : P.rowSet j q₀ ι')
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (t : P.sink Q j ι a b d) : ¬P.sink R j ι' a b d := by
  have near : P.nearBit j a ∧ P.nearBit j b ∧ P.nearBit j d := by
    rcases t with z|z|z
    · exact ⟨P.adjacent_row out z.2 da,P.adjacent_row out z.2 ((cut G v).symm bd),.inl z.2⟩
    · exact ⟨.inl z.2,P.adjacent_row out z.2 ab,P.adjacent_row out z.2 ((cut G v).symm da)⟩
    · exact ⟨P.adjacent_row out z.2 ((cut G v).symm ab),.inl z.2,P.adjacent_row out z.2 bd⟩
  exact fun t' => Frame.order_exclusive (P.interchange out ne h k h' near.1)
    (P.interchange out ne h k h' near.2.1) (P.interchange out ne h k h' near.2.2)
    (P.sink_order Q t) (P.sink_order R t')

end Xinghan.Joint
