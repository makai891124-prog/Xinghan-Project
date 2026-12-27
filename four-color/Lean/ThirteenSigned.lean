import ThirteenSpin

/-!
# 交点三角面的整数总量

正面出现次数恰好比负面多二。对一个只有 RimLaw 的抽象轮，也能
直接定位一个终止三角形，但不能凭空指定它在某个面表中的位置。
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

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)

variable {fs : List (Face V)}

noncomputable def Panel.faceSpin (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (e : Face V) :=
  P.spin Q j φ e.1 e.2.1 e.2.2

theorem Panel.total_spin (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) : (fs.map (P.faceSpin Q j φ)).sum = 2 := by
  let w := fun e : Edge V => P.chord Q j φ e.1 e.2
  have eq (xs : List (Face V)) :
      (xs.map (P.faceSpin Q j φ)).sum = ((xs.flatMap sides).map w).sum := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      simp [sides,faceSpin,spin,w,Int.add_assoc]
  obtain ⟨_,inside,order⟩ := surf
  have outer : ((border x).map w).sum = 2 :=
    P.chord_rim Q j φ (P.all_live_of_bad bad (fun _ => false))
      (Q.all_live_of_bad bad (fun _ => false))
  rw [eq,Ten.perm_sum (order.map w),List.map_append,List.sum_append,List.map_append,
    List.sum_append,Ten.sum_opposite w (P.chord_reverse Q j φ),outer]
  omega

theorem signed_faces {F : Type} (w : F → Int) (fs : List F)
    (units : ∀ f ∈ fs, w f = 0 ∨ w f = 1 ∨ w f = -1) :
    (fs.map w).sum = ((fs.filter (fun f => w f == 1)).length : Int) -
      (fs.filter (fun f => w f == -1)).length := by
  induction fs with
  | nil => rfl
  | cons a rest ih =>
    have h := ih (fun f m => units f (List.mem_cons_of_mem _ m))
    rw [List.map_cons,List.sum_cons,h]
    rcases units a List.mem_cons_self with k|k|k <;>
      simp [k] <;> omega

theorem Panel.signed_contacts (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (surf : Surface (cut G v).edge x fs) :
    (fs.filter (fun e => P.faceSpin Q j ι e == 1)).length =
      (fs.filter (fun e => P.faceSpin Q j ι e == -1)).length + 2 ∧
    (∀ e ∈ fs, P.faceSpin Q j ι e = 1 → P.sink Q j ι e.1 e.2.1 e.2.2) ∧
    (∀ e ∈ fs, P.faceSpin Q j ι e = -1 → P.sink Q j ι e.2.1 e.1 e.2.2) := by
  have h (e : Face V) (m : e ∈ fs) := P.spin_law Q bad go cutting (surf.1 e m).1
    (surf.1 e m).2.1 (surf.1 e m).2.2
  refine ⟨?_,?_,?_⟩
  · have eq := signed_faces (P.faceSpin Q j ι) fs
      (fun e m => (h e m).imp_right (Or.imp And.left And.left))
    rw [P.total_spin Q j ι bad surf] at eq
    omega
  · intro e m g
    unfold faceSpin at g
    rcases h e m with k|⟨_,k⟩|⟨k,_⟩ <;> first | exact k | omega
  · intro e m g
    unfold faceSpin at g
    rcases h e m with k|⟨k,_⟩|⟨_,k⟩ <;> first | exact k | omega

theorem Panel.locate_contact (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (rim : RimLaw (cut G v).edge x) :
    ∃ a b d, (cut G v).edge a b ∧ (cut G v).edge b d ∧ (cut G v).edge d a ∧
      P.ended Q j ι a b d := by
  apply Classical.byContradiction
  intro no
  have reject {a b d : V} (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
      (da : (cut G v).edge d a) : ¬P.sink Q j ι a b d := by
    rintro (h|h|h)
    · exact no ⟨a,b,d,ab,bd,da,h⟩
    · exact no ⟨b,d,a,bd,da,ab,h⟩
    · exact no ⟨d,a,b,da,ab,bd,h⟩
  have flat := rim (P.chord Q j ι) (P.chord_reverse Q j ι) (by
    intro a b d ab bd da
    rcases P.spin_law Q bad go cutting ab bd da with z|⟨_,t⟩|⟨_,t⟩
    · exact z
    · exact (reject ab bd da t).elim
    · exact (reject ((cut G v).symm ab) ((cut G v).symm da) ((cut G v).symm bd) t).elim)
  rw [P.chord_rim Q j ι (P.all_live_of_bad bad (fun _ => false))
    (Q.all_live_of_bad bad (fun _ => false))] at flat
  omega

end Xinghan.Joint
