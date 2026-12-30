import TreePrefix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

lemma card_run (h : Run T x a) : x.length = deg T + 1 := by
  induction h with
  | tip => rfl
  | join _ _ _ il ir => rw [List.length_append,il,ir,deg]; omega

lemma at_leaf (h : Run T x a) (d : k ≤ deg T) :
    ∃ (A : Shape) (s : List ℕ) (y z : List Digit) (b : Digit),
      (digits T).drop k = digits A ++ s ∧ x.drop k = y ++ z ∧ Run A y b := by
  induction h generalizing k with
  | tip w =>
    rw [deg] at d
    obtain rfl : k = 0 := by omega
    exact ⟨leaf,[],[w],[],w,rfl,rfl,.tip w⟩
  | @join l r x y a b g e t il ir =>
    rw [deg] at d
    by_cases f : k = 0
    · subst k
      exact ⟨fork l r,[],x ++ y,[],_,by simp,by simp,.join g e t⟩
    by_cases v : k ≤ deg l
    · obtain ⟨A,s,u,w,c,o,p,z⟩ := il v
      refine ⟨A,s ++ digits r,u,w ++ y,c,?_,?_,z⟩
      · change (printAt l 1 ++ digits r).drop k = _
        rw [List.drop_append_of_le_length (by rw [print_length]; omega),
          drop_head l 1 0 (by omega),←List.append_assoc,←o]
        rfl
      rw [List.drop_append_of_le_length (by rw [card_run g]; omega),p,List.append_assoc]
    obtain ⟨A,s,u,w,c,o,p,z⟩ := ir (k:=k-(deg l+1)) (by omega)
    refine ⟨A,s,u,w,c,?_,?_,z⟩
    · change (printAt l 1 ++ digits r).drop k = _
      rw [List.drop_append,List.drop_eq_nil_of_le (by rw [print_length]; omega),
        print_length,List.nil_append,o]
    rw [List.drop_append,List.drop_eq_nil_of_le (by rw [card_run g]; omega),
      card_run g,List.nil_append,p]

theorem extract_run (h : Run T x a) (d : (digits T).drop k = digits L ++ s) :
    ∃ b, Run L ((x.drop k).take (deg L+1)) b := by
  have e := congrArg List.length d
  simp only [List.length_drop,digits,print_length,List.length_append] at e
  obtain ⟨A,t,y,z,b,g,p,u⟩ := at_leaf h (k:=k) (by omega)
  obtain ⟨rfl,_⟩ := print_prefix A L 0 (g.symm.trans d)
  rw [p,←card_run u,List.take_left]
  exact ⟨b,u⟩

end Canopy

end Xinghan.Plane
