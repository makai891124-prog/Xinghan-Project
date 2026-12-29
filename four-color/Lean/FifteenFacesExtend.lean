import FifteenFacesWalk

/-!
连通与否也恰好决定能否恢复全部单点题的答案。若有一个静默的非恒定模式，借它翻转另一份非恒定记录，造出两份不可区分的真输入。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}
variable {l : List Border} {e : Border} {v w : Face}

def plus (F G : Paint) : Paint := fun i => F i ^^ G i

def Determines (l : List Border) :=
  ∀ x y : State,x.total=.b → y.total=.b →
    (∀ e∈l,lamp (label e) x=lamp (label e) y) → Same x y

theorem sum_edge (F G : Paint) (e : Border) :
    e.read (plus F G)=(e.read F ^^ e.read G) := by
  simp only [Border.read,plus,Bool.xor_assoc,Bool.xor_left_comm]

theorem difference (h : Connected l) (a : ∀ e∈l,e.read F=e.read G) :
    ∃ z,∀ v,G v=(F v ^^ z) := by
  have t : Silent (plus F G) l := by
    intro e m
    rw [sum_edge,a _ m,Bool.xor_self]
  obtain ⟨z,f⟩ := constant_on h t
  exact ⟨z,fun v => by rw [← f v]; simp [plus]⟩

theorem one_pair (F : Paint) : ∃ v w,v≠w ∧ F v=F w := by
  let a : Face := (.z,false)
  let b : Face := (.b,false)
  let c : Face := (.a,false)
  by_cases e : F a=F b
  · exact ⟨a,b,by decide,e⟩
  by_cases f : F a=F c
  · exact ⟨a,c,by decide,f⟩
  have aux (a b c : Bool) (e : a≠b) (f : a≠c) : b=c := by
    revert e f; cases a <;> cases b <;> cases c <;> decide
  exact ⟨b,c,by decide,aux _ _ _ e f⟩

theorem exact_see : Determines l ↔ Connected l := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    obtain ⟨F,t,u⟩ := cut k
    obtain ⟨a,b,v,p⟩ := one_pair F
    let G := fun w => decide (w=a)
    have i : ¬Constant G := by
      rintro ⟨z,e⟩
      have d := (e a).trans (e b).symm
      simp [G,v.symm] at d
    have j : ¬Constant (plus G F) := by
      rintro ⟨z,e⟩
      have d := (e a).trans (e b).symm
      simp [plus,G,v.symm,p] at d
    obtain ⟨x,f⟩ := (detected G).mpr i
    obtain ⟨y,g⟩ := (detected _).mpr j
    have d : Same x y := by
      apply h _ _ f.1 g.1
      intro e m
      rw [edge_read e f,edge_read e g,sum_edge,t _ m,Bool.xor_false]
    obtain ⟨z,e⟩ := (same_iff f g).mp d
    exact u ⟨z,fun w => by have a := e w; simpa only [plus,Bool.xor_right_inj] using a⟩
  intro h x y a b f
  apply (same_iff (displays a) (displays b)).mpr
  apply difference h
  intro e m
  rw [← edge_read e (displays a),← edge_read e (displays b),f e m]

end Xinghan.Marked.Listen.Hear.Faces
