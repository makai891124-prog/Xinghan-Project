import CoherentCurl
import CoherentLoop

/-!
# 四个自由 BC 分量取等时，负二环能在同一张二位面上实现

下面的四步是选择下一份初态的异步操作。每个角都有自己完整的十步记录。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {a : Bits G v x l c} {L : List (K G v x l c)}
  {j : K G v x l c} {b d : Bool}

open Xinghan.ReturnOrder (Frozen set_at set_off)
open Xinghan.CoherentTrap (fire Edge)
variable {T : Bits G v x l c → Prop} {q : K G v x l c → Int}
open Xinghan.CoherentTrap (Walk terminal terminal_negative)
variable {rank : K G v x l c → Nat} {phase : Bits G v x l c}

def Setup.arc (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (T : Bits G v x l c → Prop) (σ τ : Bits G v x l c) (i j : K G v x l c) : Prop :=
  T σ ∧ T τ ∧ τ = fire P.out σ i ∧ σ i ≠ τ i ∧
  (∀ k, k ≠ i → σ k = τ k) ∧ Edge P.bc P.out T i (σ i) j (σ j) ∧
  P.net fs σ i = 5 ∧ P.net fs τ i = 0 ∧ P.net fs σ j = 0 ∧ P.net fs τ j = 5 ∧
  P.jump fs σ τ i i ∧ P.jump fs σ τ i j ∧ σ j = P.out σ j ∧ τ j ≠ P.out τ j

def Setup.orbit4 (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (T : Bits G v x l c → Prop) (σ : Bits G v x l c) (i j : K G v x l c) : Prop :=
  let r := toggleAt i σ
  let t := toggleAt j r
  let y := toggleAt j σ
  P.arc fs T σ r i j ∧ P.arc fs T r t j i ∧
  P.arc fs T t y i j ∧ P.arc fs T y σ j i

theorem Setup.make_arc (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs)
    (live : ∀ s, T s → P.live s)
    (amount : ∀ s, T s → ∀ i ∈ P.bc,
      P.net fs s i = if s i ≠ P.out s i then 5 else 0)
    (mi : i ∈ P.bc) (mj : j ∈ P.bc) (ne : j ≠ i)
    (hs : T σ) (ht : T τ) (eq : τ = toggleAt i σ)
    (go : σ i ≠ P.out σ i) (old : σ j = P.out σ j)
    (stop : τ i = P.out τ i) (new : τ j ≠ P.out τ j) :
    P.arc fs T σ τ i j := by
  have off : ∀ k, k ≠ i → σ k = τ k := by
    intro k h
    rw [eq,toggleAt,set_off _ _ h]
  have rev : τ i = !σ i := by rw [eq,toggleAt,set_at]
  have diff : σ i ≠ τ i := by simp [rev]
  have update : τ = fire P.out σ i := by rw [eq,toggleAt,fire,alt_value go]
  have change : P.out σ j ≠ P.out τ j := fun e => new ((off _ ne).symm.trans (old.trans e))
  have edge : Edge P.bc P.out T i (σ i) j (σ j) :=
    ⟨mi,mj,σ,hs,update ▸ ht,rfl,go,old.symm,by rwa [← update],.inr old⟩
  have si := amount _ hs i mi
  have sj := amount _ hs j mj
  have ti := amount _ ht i mi
  have tj := amount _ ht j mj
  rw [ite_eq_left go] at si
  rw [ite_eq_right (not_not.mpr old)] at sj
  rw [ite_eq_right (not_not.mpr stop)] at ti
  rw [ite_eq_left new] at tj
  exact ⟨hs,ht,update,diff,off,edge,si,ti,sj,tj,
    P.jump_of_ne (live _ hs) (live _ ht) surface mi off diff (by omega),
    P.jump_of_ne (live _ hs) (live _ ht) surface mi off diff (by omega),old,new⟩

theorem Setup.face_pair (P : Setup G v x l f c) (ne : j ≠ i)
    (h : P.orbit4 fs T σ i j) :
    Edge P.bc P.out T i (σ i) j (σ j) ∧ Edge P.bc P.out T j (σ j) i (!(σ i)) ∧
    Walk P.bc P.out T i (σ i) i (!(σ i)) := by
  have e := h.1.2.2.2.2.2.1
  have g := h.2.1.2.2.2.2.2.1
  rw [show toggleAt i σ j = σ j from set_off _ _ ne,
    show toggleAt i σ i = !σ i from set_at _ _ _] at g
  exact ⟨e,g,.join (.edge e) (.edge g)⟩


/-- 对任意指定的 i 都可选到 j。除这两位以外，所有初始分量原封不动。
    两条符号边连续发生，继续两步回到原来的完整初态。 -/
theorem Setup.square_orbit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i)
    (init : ∃ s, T s) (live : ∀ s, T s → P.live s)
    (closed : ∀ s, T s → ∀ i ∈ P.bc, T (fire P.out s i))
    (no : ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out T i b i (!b))
    (four : P.bc.length = 4) (mi : i ∈ P.bc) :
    ∃ j ∈ P.bc, j ≠ i ∧ ∃ s, T s ∧ P.orbit4 fs T s i j ∧
      Edge P.bc P.out T i (s i) j (s j) ∧ Edge P.bc P.out T j (s j) i (!(s i)) ∧
      Walk P.bc P.out T i (s i) i (!(s i)) := by
  obtain ⟨k,mk,ne,s,hs,si,sk,rk,yi⟩ := P.square_curl surface square init live closed no four mi
  have law := (P.square_density surface square init live closed no).2 four
  have amount := fun s h i m => ((law s h).2 i m).1
  have fix := fun s h i m => ((law s h).2 i m).2
  let r := toggleAt i s
  let y := toggleAt k s
  let t := toggleAt k r
  have sync : t = toggleAt i y := toggle_comm ne s
  have hr : T r := (fix _ hs i mi).1
  have hy : T y := (fix _ hs k mk).1
  have ht : T t := (fix _ hr k mk).1
  have flips (z : Bits G v x l c) (m : T z) (a) (ma : a ∈ P.bc) :
      toggleAt a z a = P.out (toggleAt a z) a ↔ z a ≠ P.out z a := by
    rw [(fix z m a ma).2,show toggleAt a z a = !z a from set_at _ _ _]
    cases z a <;> cases P.out z a <;> decide
  have ri : r i = P.out r i := (flips _ hs i mi).mpr si
  have yk : y k ≠ P.out y k := fun e => (flips _ hs k mk).mp e sk
  have tk : t k = P.out t k := (flips _ hr k mk).mpr rk
  have ti : t i ≠ P.out t i := by
    rw [sync]
    exact fun e => (flips _ hy i mi).mp e yi
  have back : y = toggleAt i t := by rw [sync,toggle_inverse]
  have cycle : P.orbit4 fs T s i k :=
    ⟨P.make_arc surface live amount mi mk ne hs hr rfl si sk ri rk,
     P.make_arc surface live amount mk mi (Ne.symm ne) hr ht rfl rk ri tk ti,
     P.make_arc surface live amount mi mk ne ht hy back ti tk yi yk,
     P.make_arc surface live amount mk mi (Ne.symm ne) hy hs (toggle_inverse k s).symm yk yi sk si⟩
  exact ⟨k,mk,ne,s,hs,cycle,P.face_pair ne cycle⟩


end Xinghan.Joint
