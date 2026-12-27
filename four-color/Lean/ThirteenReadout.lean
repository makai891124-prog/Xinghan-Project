import ThirteenSigned

/-!
# 不同顶点沿同一行读取第 0、4、5、9、10 时刻

第十步的终值另记，不把它和第零时刻粘合。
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


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}

open Xinghan.Ten (Time)

def Frame.allows (m : Frame) (k : Ink) :=
  (k = A ∧ m.a) ∨ (k = B ∧ m.b) ∨ (k = C ∧ m.c) ∨ (k = D ∧ m.d)

def Frame.before (m : Frame) (k : Ink) :=
  (k = A ∧ m.prevA) ∨ (k = B ∧ m.c) ∨ (k = C ∧ m.prevC) ∨ (k = D ∧ m.b)

theorem Panel.slots (P : Panel G v x l f c) (Q : Panel G v x l f c') [Nonempty α]
    (bad : ¬ DoubleUse G v) (go : P.batch Q φ χ) (h : Q.unmovedAD χ)
    (mu : u ∈ l) (i : α) :
    (P.part φ u).allows (P.history (φ i) u 0) ∧
    (Q.part χ u).before (P.history (φ i) u 4) ∧
    (Q.part χ u).allows (P.history (φ i) u 5) := by
  obtain ⟨aa,cc,bb,dd⟩ := P.batch_four (Q := Q) bad go mu
  have r : (Q.lastPart χ u).root ↔ (Q.part χ u).root :=
    (Frame.tint_root _ _ (Q.frame_good u) (Q.part_sub χ u)).trans (h u).symm
  simp only [Frame.prevA,Frame.prevC,r] at aa cc
  have five : f (P.history (φ i) u 5) = Q.start (χ i) u :=
    (P.read_five (P.all_live_of_bad bad _)).trans (congrFun (go i) u)
  have zero : f (P.history (φ i) u 0) = P.start (φ i) u :=
    P.history_ink (P.all_live_of_bad bad _) 0 (by decide) u
  refine ⟨?_,?_,?_⟩
  · cases e : P.history (φ i) u 0 <;> rw [e] at zero <;> simp [Frame.allows] <;>
      exact ⟨i,zero.symm⟩
  · cases e : P.history (φ i) u 4 <;> simp [Frame.before]
    · exact aa.mpr ⟨i,e⟩
    · exact bb.mpr ⟨i,e⟩
    · exact cc.mpr ⟨i,e⟩
    · exact dd.mpr ⟨i,e⟩
  · cases e : P.history (φ i) u 5 <;> rw [e] at five <;> simp [Frame.allows] <;>
      exact ⟨i,five.symm⟩

def ViewPair.readout (m : ViewPair) (g h : Time → Ink) :=
  (m.now.la → g 0 = A ∧ h 4 = C ∧ h 5 = A) ∧
  (m.now.ld → g 0 = D ∧ h 4 = A ∧ h 5 = D) ∧
  (m.now.lc → g 0 = C ∧ h 4 = D ∧ h 5 = B) ∧
  (m.now.b → g 0 = B ∧ h 4 = B ∧ h 5 = C) ∧
  (m.mid.lc → g 4 = B ∧ h 0 = C) ∧
  (m.mid.lb → g 4 = D ∧ h 0 = B) ∧
  (m.mid.rootA → g 4 = A ∧ h 0 = A) ∧
  (m.mid.d ∧ m.mid.root → g 4 = C ∧ h 0 = D)

theorem ViewPair.read_marks {m : ViewPair} {g h : Time → Ink}
    (f : m.outside) (n : m.now.allows (g 0)) (p : m.mid.before (g 4))
    (i : m.mid.allows (h 0)) (b : m.reverseBC.mid.before (h 4))
    (w : m.reverseBC.mid.allows (h 5)) : m.readout g h := by
  unfold readout
  simp only [outside,reverseBC,Frame.allows,Frame.before,Frame.la,Frame.ld,Frame.lc,Frame.lb,
    Frame.rootA,Frame.good,Frame.prevC,Frame.prevA,Frame.root,Frame.ad,Frame.bc] at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intro k
  all_goals first | (clear p i; grind only) | (clear n b w; grind only)

theorem Panel.row_readout (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (m : P.nearBit j a) (ma : a ∈ l) (i : Bits G v x l c') :
    (P.slice Q ι a).readout (P.history (ι i) a) (Q.history i a) := by
  obtain ⟨u,_,r⟩ := P.near_shape Q cutting m
  obtain ⟨_,_,_,_,k⟩ := cutting.2
  obtain ⟨n,p,_⟩ := P.slots Q bad go.1 (fun _ => Iff.rfl) ma i
  obtain ⟨s,b,w⟩ := Q.slots P bad go.2.1 (P.row_root cutting.1 k) ma i
  apply ViewPair.read_marks u n p s <;> rw [r]
  · exact b
  · exact w

end Xinghan.Joint
