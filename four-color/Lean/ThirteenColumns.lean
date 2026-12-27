import ThirteenWindow
import ThirteenDuet

/-!
# 从同一块的两批实际起点构造两列

两批都按同一个索引类型读取。每个顶点的取色是存在命题，邻边的传递
则使用同一份见证。返回列只有在自由的 AD 分量处才可能需要对调。
-/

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
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}


def Frame.tint (m k : Frame) : Frame :=
  ⟨k.a,k.b,k.c,k.d,m.root⟩

def Frame.subset (k m : Frame) := k.good ∧ (k.a → m.a) ∧ (k.b → m.b) ∧
  (k.c → m.c) ∧ (k.d → m.d)

def Frame.twisted (m : Frame) := m.side ∧ m.a ∧ m.d

def Frame.columns (m k n : Frame) : Window :=
  ⟨m.ad,m.side,k.a ∨ k.b,k.d ∨ k.c,
    (m.twisted ∧ n.d) ∨ (¬ m.twisted ∧ (n.a ∨ n.b)),
    (m.twisted ∧ n.a) ∨ (¬ m.twisted ∧ (n.d ∨ n.c))⟩

variable {m n k t r₁ r₂ : Frame}

theorem Frame.subset_ad (hm : m.good) (hk : k.subset m) : k.ad ↔ m.ad := by
  simp only [subset,good,ad,bc] at *
  grind only

theorem Frame.columns_out (hm : m.good) (hk : k.subset m) :
    ((m.columns k n).atD ↔ k.d) ∧ ((m.columns k n).nonD ↔ k.nonD) ∧
    ((m.columns k n).ac ↔ k.ac) ∧ ((m.columns k n).bd ↔ k.bd) ∧
    ((m.columns k n).low ∨ (m.columns k n).high) := by
  have := Frame.subset_ad hm hk
  simp only [columns,Window.atD,Window.nonD,Window.ac,Window.bd,nonD,ac,bd,subset,good,ad,bc] at *
  grind only

theorem Frame.columns_back (hm : m.good) (hn : n.subset m) :
    ((m.columns k n).prevC ↔ (m.tint n).prevC) ∧
    ((m.columns k n).prevNonC ↔ (m.tint n).prevNonC) ∧
    ((m.columns k n).prevBC ↔ (m.tint n).prevBC) ∧
    ((m.columns k n).prevAD ↔ (m.tint n).prevAD) ∧
    ((m.columns k n).backL ∨ (m.columns k n).backH) := by
  have := Frame.subset_ad hm hn
  simp only [columns,Window.prevNonC,Window.prevBC,Window.prevAD,Window.prevA,Window.prevC,
    tint,prevNonC,prevBC,prevAD,prevA,prevC,twisted,root,subset,good,ad,bc] at *
  by_cases h : m.side <;> grind only

theorem Frame.twist_sync (hm : m.good) (ht : t.good) (link : m.link t) (same : m.ad ↔ t.ad) :
    m.twisted ↔ t.twisted := by
  unfold Frame.link at link
  simp only [twisted,good,roam,ad,bc] at *
  grind only

theorem Frame.walk_cols (_hm : m.good) (hk : k.subset m) (hn : n.subset m)
    (h : (m.columns k n).walk) : m.roam := by
  simp only [Window.walk,Window.opened,columns,twisted,subset,good,roam,ad,bc] at *
  grind only

theorem Frame.link_cols (hm : m.good) (ht : t.good)
    (hk : k.subset m) (hn : n.subset m) (ha : r₁.subset t) (hb : r₂.subset t)
    (l₁ : k.link r₁) (l₂ : n.link r₂) (base : m.link t) :
    (m.columns k n).link (t.columns r₁ r₂) := by
  refine ⟨fun same => ?_,fun a b =>
    base.2.2 (walk_cols hm hk hn a) (walk_cols ht ha hb b)⟩
  change m.ad ↔ t.ad at same
  have sync := twist_sync hm ht base same
  have step {a b : Frame} (a' : a.subset m) (b' : b.subset t) (l : a.link b) :
      (a.a ↔ b.d) ∧ (a.d ↔ b.a) ∧ (a.b ↔ b.c) ∧ (a.c ↔ b.b) := by
    have := (subset_ad hm a').trans (same.trans (subset_ad ht b').symm)
    have ag := a'.1
    have bg := b'.1
    simp only [link,good,ad,bc] at *
    grind only
  have s₁ := step hk ha l₁
  have s₂ := step hn hb l₂
  simp only [columns]
  grind only

def Panel.part (P : Panel G v x l f c) (φ : α → Bits G v x l c) (a : V) : Frame :=
  ⟨∃ i, P.start (φ i) a = f A,∃ i, P.start (φ i) a = f B,
   ∃ i, P.start (φ i) a = f C,∃ i, P.start (φ i) a = f D,P.rSide a⟩

theorem Panel.part_id (P : Panel G v x l f c) (a : V) : P.part id a = P.frame a := rfl

theorem Panel.part_sub (P : Panel G v x l f c) [Nonempty α]
    (φ : α → Bits G v x l c) (a : V) : (P.part φ a).subset (P.frame a) := by
  have sub {k : Ink} : (∃ i, P.start (φ i) a = f k) → P.can a k :=
    fun ⟨i,h⟩ => ⟨φ i,h⟩
  refine ⟨?_,sub,sub,sub,sub⟩
  have t := P.frame_good a
  constructor
  · exact fun h k => t.mp (h.imp sub sub) (k.imp sub sub)
  intro no
  let i : α := Classical.choice inferInstance
  by_cases eq : mask c a = (f B).1
  · exact (no ((P.bc_two eq (φ i)).imp (fun e => ⟨i,e⟩) (fun e => ⟨i,e⟩))).elim
  exact (P.ad_two eq (φ i)).imp (fun e => ⟨i,e⟩) (fun e => ⟨i,e⟩)

theorem Panel.part_link (P : Panel G v x l f c) [Nonempty α]
    (φ : α → Bits G v x l c) (e : (cut G v).edge a b) :
    (P.part φ a).link (P.part φ b) := by
  have rule {s t : Ink} (left : ∀ ξ, P.start ξ a = f s ∨ P.start ξ a = f t)
      (right : ∀ ξ, P.start ξ b = f s ∨ P.start ξ b = f t) :
      ((∃ i, P.start (φ i) a = f s) ↔ ∃ i, P.start (φ i) b = f t) ∧
      ((∃ i, P.start (φ i) a = f t) ↔ ∃ i, P.start (φ i) b = f s) := by
    have ne (i) := (valid (pin := lanePin x l) P.proper (φ i)).1 _ _ e
    constructor <;> constructor <;> rintro ⟨i,k⟩
    · exact ⟨i,(right (φ i)).resolve_left (fun h => ne i (k.trans h.symm))⟩
    · exact ⟨i,(left (φ i)).resolve_right (fun h => ne i (h.trans k.symm))⟩
    · exact ⟨i,(right (φ i)).resolve_right (fun h => ne i (k.trans h.symm))⟩
    · exact ⟨i,(left (φ i)).resolve_left (fun h => ne i (h.trans k.symm))⟩
  have ad (a : V) := Frame.subset_ad (P.frame_good a) (P.part_sub φ a)
  have bc (a : V) (k : (P.part φ a).bc) : (P.frame a).bc :=
    k.imp (P.part_sub φ a).2.2.1 (P.part_sub φ a).2.2.2.1
  refine ⟨fun h k => rule (P.ad_two (P.frame_ad.mp ((ad a).mp h)))
    (P.ad_two (P.frame_ad.mp ((ad b).mp k))),
    fun h k => rule (P.bc_two (P.frame_bc.mp (bc a h))) (P.bc_two (P.frame_bc.mp (bc b k))),?_⟩
  have roam (a : V) : (P.part φ a).roam → (P.frame a).roam :=
    Or.imp (ad a).mp (fun m => ⟨(P.part_sub φ a).2.2.1 m.1,(P.part_sub φ a).2.2.2.1 m.2⟩)
  exact fun h k => (P.frame_link e).2.2 (roam a h) (roam b k)

end Xinghan.Joint
