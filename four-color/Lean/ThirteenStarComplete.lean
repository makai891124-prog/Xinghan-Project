import ThirteenStarArm

/-! 六次外侧进入形成一个完整的模十二周期。首尾的两个外点由有向面唯一给出。 -/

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

variable {D : V → Int}

def FanSix (fs : List (Face V)) (u z a b d e g h : V) :=
  CyclicFace fs u z a ∧ CyclicFace fs u a b ∧ CyclicFace fs u b d ∧
  CyclicFace fs u d e ∧ CyclicFace fs u e g ∧ CyclicFace fs u g h ∧ CyclicFace fs u h z

def Panel.six_entries (P : Panel G v x l f c) (fs : List (Face V))
    (u a b d e g h : V) :=
  [a,b,d,e,g,h].Nodup ∧ (P.entries fs u).Perm [(a,u),(b,u),(d,u),(e,u),(g,u),(h,u)]

def StarRun.complete_arm (fs : List (Face V)) (u z : V) :=
  t.site fs u ∧ t.flip.site fs z ∧
  ∃ a b d e g h, FanSix fs u z a b d e g h ∧ P.six_entries fs u a b d e g h ∧
    (∀ y, CyclicFace fs u z y → y = a) ∧ (∀ y, CyclicFace fs u y z → y = h)

theorem Panel.in_entry (P : Panel G v x l f c) (m : CyclicFace fs u z a)
    (ad : (P.frame a).ad) : (a,u) ∈ P.entries fs u :=
  List.mem_filter.mpr ⟨cyclic_side m,decide_eq_true ⟨rfl,ad⟩⟩

theorem underlying_nodup {xs : List α} {F : α → Int}
    (n : (xs.map F).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at n
    exact List.nodup_cons.mpr ⟨fun m => n.1 (List.mem_map.mpr ⟨_,m,rfl⟩),ih n.2⟩

theorem distinct_six (D : V → Int)
    (r₂ : (D b - D a - 2) % 12 = 0) (r₃ : (D d - D b - 2) % 12 = 0)
    (r₄ : (D e - D d - 2) % 12 = 0) (r₅ : (D g - D e - 2) % 12 = 0)
    (r₆ : (D h - D g - 2) % 12 = 0) :
    [a,b,d,e,g,h].Nodup := by
  have p : [D a,D b,D d,D e,D g,D h].Nodup := by
    simp [List.nodup_cons]
    omega
  exact underlying_nodup (F := D) p

theorem Panel.gather_six (P : Panel G v x l f c) (count : P.degreeAD fs u = 6)
    (n : [a,b,d,e,g,h].Nodup)
    (s₁ : (a,u) ∈ P.entries fs u) (s₂ : (b,u) ∈ P.entries fs u)
    (s₃ : (d,u) ∈ P.entries fs u) (s₄ : (e,u) ∈ P.entries fs u)
    (s₅ : (g,u) ∈ P.entries fs u) (s₆ : (h,u) ∈ P.entries fs u) :
    P.six_entries fs u a b d e g h := by
  refine ⟨n,List.Perm.symm (subset_perm_of_nodup ?_ ?_ count.symm)⟩
  · simpa [List.nodup_cons] using n
  intro i q
  simp only [List.mem_cons,List.not_mem_nil] at q
  grind only

theorem StarRun.complete (m : t.arm fs u z D) : t.complete_arm fs u z := by
  obtain ⟨surf,len,p,q,⟨a,s₁⟩,step⟩ := m
  have a₁ := P.gap_outer surf t.out p.1.1 q.1.1 s₁
  have r₁ := step _ _ s₁
  simp [unitOf,a₁] at r₁
  have m' : t.arm fs u z D := ⟨surf,len,p,q,⟨a,s₁⟩,step⟩
  obtain ⟨b,s₂,a₂,r₂⟩ := t.next_on_arm m' s₁ (by omega)
  obtain ⟨d,s₃,a₃,r₃⟩ := t.next_on_arm m' s₂ (by omega)
  obtain ⟨e,s₄,a₄,r₄⟩ := t.next_on_arm m' s₃ (by omega)
  obtain ⟨g,s₅,a₅,r₅⟩ := t.next_on_arm m' s₄ (by omega)
  obtain ⟨h,s₆,a₆,r₆⟩ := t.next_on_arm m' s₅ (by omega)
  have n := distinct_six D r₂ r₃ r₄ r₅ r₆
  have all := P.gather_six p.2.2.1 n (P.in_entry s₁ a₁) (P.in_entry s₂ a₂)
    (P.in_entry s₃ a₃) (P.in_entry s₄ a₄) (P.in_entry s₅ a₅) (P.in_entry s₆ a₆)
  have loc (y : V) (m : (y,u) ∈ P.entries fs u) :
      y = a ∨ y = b ∨ y = d ∨ y = e ∨ y = g ∨ y = h := by
    simpa using all.2.mem_iff.mp m
  have left (y : V) (l : CyclicFace fs u z y) : y = a := by
    have t' := P.gap_outer surf t.out p.1.1 q.1.1 l
    have now := step _ _ l
    simp [unitOf,t'] at now
    rcases loc y (P.in_entry l t') with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | omega
  have right (y : V) (l : CyclicFace fs u y z) : y = h := by
    have t' := P.gap_outer surf t.out q.1.1 p.1.1 (cyclic_next (cyclic_next l))
    have now := t.last_on_arm m' l
    obtain ⟨w,k⟩ := P.across surf p.1.1 l
    rcases loc y (P.in_entry k t') with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | omega
  obtain ⟨y,k⟩ := P.across surf p.1.1 s₁
  exact ⟨p,q,a,b,d,e,g,h,⟨s₁,s₂,s₃,s₄,s₅,s₆,right y k ▸ k⟩,all,left,right⟩

end Xinghan.Joint
