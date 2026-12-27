import ThirteenStarResidue

/-! 在每一端沿六个外点走，A 点和 D 点各自遍历三个余数。 -/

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

variable {y : V}

noncomputable def StarRun.slope (u y : V) := (t.front y).rise (t.front u)

theorem StarRun.from_a (p : t.site fs u) (l : (cut G v).edge y u)
    (a : (t.front y).now.la) :
    (t.slope u y = 4 ∧ (Q.frame y).rootA) ∨
    (t.slope u y = 2 ∧ (Q.frame y).lc) ∨ t.slope u y = 0 :=
  ViewPair.rise_a a p.1.2 p.2.2.2.1 (Q.frame_good _) (Q.frame_link l)

theorem StarRun.from_d (p : t.site fs u) (l : (cut G v).edge y u)
    (a : (t.front y).now.ld) :
    (t.slope u y = -2 ∧ (Q.frame y).rootA) ∨
    (t.slope u y = 0 ∧ (Q.frame y).lb) ∨ t.slope u y = 2 :=
  ViewPair.rise_d a p.1.2 p.2.2.2.1 (Q.frame_good _) (Q.frame_link l)

theorem StarRun.slope_step (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.site fs u) (m : CyclicFace fs u a b)
    (one : (P.frame a).ad) (two : (P.frame b).ad) :
    ((t.front a).now.la ↔ (t.front b).now.ld) ∧
    ((t.front a).now.ld ↔ (t.front b).now.la) ∧
    (t.slope u b - t.slope u a - 2) % 6 = 0 := by
  have h := t.aligned surf len m (.inl p.1.1)
  have az := t.outer_now one
  have aw := t.outer_now two
  have v := ViewPair.aligned_rot h
  have g := ViewPair.aligned_outer v az
  have f := ViewPair.aligned_outer (ViewPair.aligned_rot v) aw
  have j := v.2.1.2.2.2.1.1.1 az aw
  refine ⟨?_,?_,ViewPair.rise_outer h p.1.2 az aw⟩
  all_goals
    simp only [Frame.fixedAD,Frame.la,Frame.ld] at g f ⊢
    grind only

def StarRun.place (u a : V) (n : Int) :=
  (cut G v).edge a u ∧ (P.frame a).ad ∧ (t.slope u a - n) % 6 = 0

theorem StarRun.arm_places (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (k : t.complete_arm fs u z) (n : Int)
    (even : n % 2 = 0) :
    (∃ a, (t.front a).now.la ∧ t.place u a n) ∧
    (∃ d, (t.front d).now.ld ∧ t.place u d n) := by
  obtain ⟨p,q,a,b,d,e,g,h,⟨s₁,s₂,s₃,s₄,s₅,s₆,_⟩,ent,_,_⟩ := k
  have get (y : V) (m : (y,u) ∈ [(a,u),(b,u),(d,u),(e,u),(g,u),(h,u)]) :
      (P.frame y).ad := (show P.into u (y,u) from
        of_decide_eq_true (List.mem_filter.mp (ent.2.mem_iff.mpr m)).2).2
  have a₁ := get a (by simp)
  have a₂ := get b (by simp)
  have a₃ := get d (by simp)
  have a₄ := get e (by simp)
  have a₅ := get g (by simp)
  have a₆ := get h (by simp)
  obtain ⟨f₁,r₁,l₁⟩ := t.slope_step surf len p s₂ a₁ a₂
  obtain ⟨f₂,r₂,l₂⟩ := t.slope_step surf len p s₃ a₂ a₃
  obtain ⟨f₃,r₃,l₃⟩ := t.slope_step surf len p s₄ a₃ a₄
  obtain ⟨f₄,r₄,l₄⟩ := t.slope_step surf len p s₅ a₄ a₅
  obtain ⟨f₅,r₅,l₅⟩ := t.slope_step surf len p s₆ a₅ a₆
  have first := (edges_of_cyclic surf s₁).2.2
  have fixed := ViewPair.aligned_outer
    (ViewPair.aligned_rot (t.aligned surf len s₂ (.inl p.1.1))) (t.outer_now a₁)
  have par : t.slope u a % 2 = 0 := by
    rcases fixed with aa|dd
    · have := t.from_a p first aa
      omega
    have := t.from_d p first dd
    omega
  have odd_group (B : V → Prop) (i : B a) (j : B d) (k : B g) :
      ∃ x, B x ∧ t.place u x n := by
    by_cases c₁ : (t.slope u a - n) % 6 = 0
    · exact ⟨_,i,first,a₁,c₁⟩
    by_cases c₃ : (t.slope u d - n) % 6 = 0
    · exact ⟨_,j,(edges_of_cyclic surf s₃).2.2,a₃,c₃⟩
    exact ⟨_,k,(edges_of_cyclic surf s₅).2.2,a₅,by omega⟩
  have even_group (B : V → Prop) (i : B b) (j : B e) (k : B h) :
      ∃ x, B x ∧ t.place u x n := by
    by_cases c₂ : (t.slope u b - n) % 6 = 0
    · exact ⟨_,i,(edges_of_cyclic surf s₂).2.2,a₂,c₂⟩
    by_cases c₄ : (t.slope u e - n) % 6 = 0
    · exact ⟨_,j,(edges_of_cyclic surf s₄).2.2,a₄,c₄⟩
    exact ⟨_,k,(edges_of_cyclic surf s₆).2.2,a₆,by omega⟩
  rcases fixed with aa|dd
  · exact ⟨odd_group (fun y => (t.front y).now.la) aa
      (r₂.mp (f₁.mp aa)) (r₄.mp (f₃.mp (r₂.mp (f₁.mp aa)))),
      even_group (fun y => (t.front y).now.ld) (f₁.mp aa)
      (f₃.mp (r₂.mp (f₁.mp aa))) (f₅.mp (r₄.mp (f₃.mp (r₂.mp (f₁.mp aa)))))⟩
  exact ⟨even_group (fun y => (t.front y).now.la) (r₁.mp dd)
    (r₃.mp (f₂.mp (r₁.mp dd))) (r₅.mp (f₄.mp (r₃.mp (f₂.mp (r₁.mp dd))))),
    odd_group (fun y => (t.front y).now.ld) dd (f₂.mp (r₁.mp dd))
    (f₄.mp (r₃.mp (f₂.mp (r₁.mp dd))))⟩

end Xinghan.Joint
