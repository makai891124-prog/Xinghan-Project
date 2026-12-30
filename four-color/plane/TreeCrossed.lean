import TreeExample

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

lemma second_five {u v w x y z : Digit} (ok : parses rightSix [u,v,w,x,y,z]) :
    ∃ P Q K M S, valid5 P Q K M S ∧
      v-u = P+Q ∧ w-v = Q+K+M ∧ x-w = K ∧ y-x = K+M+S ∧ z-y = S := by
  unfold rightSix at ok
  obtain ⟨h,k,r,e⟩ := ok
  have d := differences6 _ _ _ e
  let P := pivot h
  let Q := pivot (rhs h)
  let K := pivot (lhs (rhs (rhs h)))
  let M := pivot (rhs (rhs h))
  let S := pivot (rhs (rhs (rhs h)))
  refine ⟨P,Q,K,M,S,?_,?_⟩
  · simp only [alive_iff] at k
    exact ⟨k.2.1,k.2.2.2.1,k.2.2.2.2.1.2.1,k.2.2.2.2.2.1,k.2.2.2.2.2.2.2.1⟩
  · simp only [steps_fork,show ∀ u, steps leaf u = [] from fun _ => rfl,
      List.cons_append,List.nil_append,List.cons.injEq,cross,fringeR,fringeL,
      add_zero,zero_add,and_true] at d
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := d
    rw [←h₁,←h₂,←h₃,←h₄,←h₅]
    unfold P Q K M S
    refine ⟨?_,?_,?_,?_,?_⟩ <;> abel

theorem crossed_impossible (u v w x y z : Digit)
    (p : parses leftSix [u,v,w,x,y,z]) (q : parses rightSix (wire u v w x y z)) :
    False := by
  obtain ⟨A,B,C,D,E,⟨a₁,a₂,a₃,a₄,a₅⟩,j,k,l,m,n⟩ := first_five p
  obtain ⟨_,Q,K,M,S,⟨_,q₁,q₂,q₃,q₄⟩,_,f,g,h,t⟩ := second_five q
  obtain ⟨e₁,e₂,e₃,e₄⟩ := crossed_rows A B C D E Q K M S
    (by rw [←f,←j,←k]; abel) (by rw [←g,←l,←m]; abel)
    (by rw [←h,←m]; abel) (by rw [←t,←m,←n]; abel)
  rw [e₁] at q₁
  rw [e₂] at q₂
  rw [e₃] at q₃
  rw [e₄] at q₄
  exact compressed A B C D E a₁ a₂ a₃ a₄ a₅ q₁ q₂ q₃ q₄

theorem ordered_works : shared leftSix rightSix := by
  have a := Run.join (.tip 2) (.tip 0) (by decide)
  have b := Run.join (.tip 0) (.tip 1) (by decide)
  have c := Run.join a (.tip 2) (by decide)
  have d := Run.join (.tip 2) c (by decide)
  have e := Run.join d (.tip 0) (by decide)
  have f := Run.join e (.tip 1) (by decide)
  have g := Run.join (Run.join (.tip 0) (.tip 2) (by decide)) b (by decide)
  have h := Run.join (.tip 2) g (by decide)
  have i := Run.join (.tip 2) h (by decide)
  exact ⟨[2,2,0,2,0,1],parses_run.mpr ⟨0,f⟩,parses_run.mpr ⟨0,i⟩⟩

end Canopy

end Xinghan.Plane
