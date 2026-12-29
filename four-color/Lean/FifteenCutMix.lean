import FifteenCutBuild

/-!
成组移动以后逐项核对库存。每个带两点或三点且单独限制起点的列都能作锚。
-/
namespace Xinghan.Marked.Cut

open Wheel

theorem lifts (b c d e f g h : Nat) (p : 0<c+e+f+h) :
    winning (stock b c d e f g h) := by
  rcases c with _|c
  case succ =>
    refine ⟨_,?_,at_zero (s:=[C]) (Or.inl rfl) e b c d f g h⟩
    rw [stock,show lots [C,A] (c+1)=[C,A]++lots [C,A] c by rfl,first_up,idle]
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append,List.count_cons,List.count_nil,Nat.zero_add]
    ac_rfl
  rcases f with _|f
  case succ =>
    refine ⟨_,?_,at_zero (s:=[F,A]) (Or.inr (Or.inl rfl)) e b 0 d f g h⟩
    rw [stock,show lots [F,A,A] (f+1)=[F,A,A]++lots [F,A,A] f by rfl,first_up,idle]
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append,List.count_cons,List.count_nil,Nat.zero_add]
    ac_rfl
  rcases h with _|h
  case succ =>
    refine ⟨_,?_,at_zero (s:=[H,A]) (Or.inr (Or.inr rfl)) e b 0 d 0 g h⟩
    rw [stock,show lots [H,A,A] (h+1)=[H,A,A]++lots [H,A,A] h by rfl,first_up,idle]
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append,List.count_cons,List.count_nil,Nat.zero_add]
    ac_rfl
  cases e with
  | zero => omega
  | succ e =>
    refine ⟨_,?_,at_one b d e g⟩
    rw [stock,show lots [E,A] (e+1)=[E,A]++lots [E,A] e by rfl,higher]
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append,lots,List.count_cons,List.count_nil,Nat.zero_add,Nat.add_zero]
    ac_rfl


theorem pair_start {w : Strip}
    (a : w=[G,B,A] ∨ w=[D,G,A] ∨ w=[G,G,A,A] ∨ w=[B,D])
    (b d g : Nat) : solo (w++idle b 0 d 0 g 0)=1 := by
  apply close_loop (i:=0) (j:=0) (by decide) _ (resting ..)
  apply cropped _ _ _ _ _ (by decide)
  · intro i l
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      rcases a with rfl|rfl|rfl|rfl <;> rfl
  rcases a with rfl|rfl|rfl|rfl <;> simp

theorem light (b d g : Nat) (n : 3≤b+d+2*g)
    (x : 0<d+g) (y : 0<b+g) : winning (stock b 0 d 0 0 g 0) := by
  cases g with
  | zero =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    refine ⟨_,?_,pair_start (w:=[B,D]) (by simp) b d 0⟩
    apply List.perm_iff_count.mpr
    intro i
    simp only [stock,idle,List.count_append,lots,List.count_cons,List.count_nil,Nat.zero_add,Nat.add_zero]
    ac_rfl
  | succ g =>
    rcases b with _|b
    case succ =>
      refine ⟨_,?_,pair_start (w:=[G,B,A]) (by simp) b d g⟩
      apply List.perm_iff_count.mpr
      intro i
      simp only [stock,idle,List.count_append,lots,List.count_cons,List.count_nil,Nat.zero_add,Nat.add_zero]
      ac_rfl
    rcases d with _|d
    case succ =>
      refine ⟨_,?_,pair_start (w:=[D,G,A]) (by simp) 0 d g⟩
      apply List.perm_iff_count.mpr
      intro i
      simp only [stock,idle,List.count_append,lots,List.count_cons,List.count_nil,Nat.zero_add,Nat.add_zero]
      ac_rfl
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show g≠0 by omega)
    refine ⟨_,?_,pair_start (w:=[G,G,A,A]) (by simp) 0 0 g⟩
    apply List.perm_iff_count.mpr
    intro i
    simp only [stock,idle,List.count_append,lots,List.count_cons,List.count_nil,Nat.zero_add,Nat.add_zero]
    ac_rfl

end Xinghan.Marked.Cut
