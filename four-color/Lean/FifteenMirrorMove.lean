import FifteenMirrorRim

/-!
一段若能从指定入口走到指定出口，就可以只写入这段自己的环边，保持其他全部名字不动。闭合时首边与末边接缝使用相同的值。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}

theorem front_eq (a : Agree g f (rim A)) (j : P) : atFront g j A=atFront f j A := by
  cases A with
  | nil => rfl
  | cons p _ => exact a p.1 List.mem_cons_self

theorem path_eq (a : Agree g f (rim A)) (b : Agree g f (pins A)) (j : P) :
    path g j A ↔ path f j A := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    obtain ⟨e,m⟩ := v
    have l : Agree g f (rim A) := fun x t => a _ (List.mem_cons_of_mem _ t)
    have r : Agree g f (pins A) := fun x t => b _ (List.mem_cons_of_mem _ t)
    rw [path,path,front_eq l,ih l r,a e List.mem_cons_self,b m List.mem_cons_self]

theorem aside_rim (a : apart (rim ((e,m)::A)) (pins ((e,m)::A))) :
    apart (rim A) (pins A) := by
  intro x p q
  exact a x (List.mem_cons_of_mem _ p) (List.mem_cons_of_mem _ q)

variable [DecidableEq E]

theorem route (n : (rim A).Nodup) (v : apart (rim A) (pins A))
    (u : run (letters f A) i=some j) :
    ∃ g : E → P, (∀ x, x∉rim A → g x=f x) ∧ atFront g j A=i ∧ path g j A := by
  induction A generalizing i with
  | nil =>
    have a : some i=some j := u
    exact ⟨f,fun x _ => rfl, (Option.some.inj a).symm, trivial⟩
  | cons p A ih =>
    obtain ⟨e,m⟩ := p
    change (e::rim A).Nodup at n
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    obtain ⟨k,w,r⟩ := made.mp (show run (f m::letters f A) i=some j from u)
    obtain ⟨g,l,c,t⟩ := ih b (aside_rim v) r
    let d := put e i g
    have p1 : Agree d g (rim A) := by
      intro x h
      exact put_off (fun z : x=e => a (z ▸ h)) _ _
    have p2 : Agree d g (pins ((e,m)::A)) := by
      intro x h
      exact put_off (fun z : x=e => v e List.mem_cons_self (z ▸ h)) _ _
    have p3 : m∉rim A := fun z => v m (List.mem_cons_of_mem _ z) List.mem_cons_self
    refine ⟨d,?_,put_at ..,?_,(path_eq p1 (fun x h => p2 x (List.mem_cons_of_mem _ h)) j).mpr t⟩
    · intro x h
      have y : x≠e ∧ x∉rim A := not_or.mp (fun z => h (List.mem_cons.mpr z))
      exact (put_off y.1 i g).trans (l _ y.2)
    rw [p2 m List.mem_cons_self,l _ p3,front_eq p1,c]
    simpa [d] using w

theorem fill (n : (rim A).Nodup) (v : apart (rim A) (pins A))
    (u : Returns (letters f A)) :
    ∃ g : E → P, (∀ x, x∉rim A → g x=f x) ∧ Proper (loop A) g := by
  cases A with
  | nil => exact ⟨f,fun x _ => rfl,by simp [loop,Proper]⟩
  | cons p A =>
    obtain ⟨e,m⟩ := p
    obtain ⟨i,h⟩ := u
    obtain ⟨g,a,c,b⟩ := route n v h
    change g e=i at c
    exact ⟨g,a,(line_at ((e,m)::A) g e).mpr (c.symm ▸ b)⟩

end Xinghan.Marked.Mirror
