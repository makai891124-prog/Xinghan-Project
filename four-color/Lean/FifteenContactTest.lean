import FifteenContactView

/-!
若同一侧对所有外接体都给出相同的存在性答案，抽取的类别必相同。
反向由视图等式直接替换一次接合中的内部见证。
-/

namespace Xinghan.Marked.Contact

open Q

variable {R S T : Signal} {k : Int}

theorem replace_left (h : Law R) (g : Law T) (e : view R = view S) :
    Vertex R T → Vertex S T := by
  rintro ⟨j,p,q,x,y,w⟩
  have f : Avoid S j q := by
    have l := ceiling h x
    have r := ceiling g y
    have step : Avoid R j q := ⟨p,x,w⟩
    have z0 := congrArg View.base e
    have z1 := congrArg View.first e
    have z2 := congrArg View.second e
    have z3 := congrArg View.high e
    simp only [view] at z0 z1 z2 z3
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · have q0 := floorTest g y
      subst q
      exact z0 ▸ step
    · rw [← z1]
      exact step
    · rw [← z2]
      exact step
    · have p0 := floorTest h x
      subst p
      exact ⟨.z,z3 ▸ x,w⟩
  obtain ⟨u,d,t⟩ := f
  exact ⟨j,u,q,d,y,t⟩

theorem congruent (h : Law R) (s : Law S) (g : Law T)
    (e : view R = view S) : Vertex R T ↔ Vertex S T :=
  ⟨replace_left h g e,replace_left s g e.symm⟩

def tester (m : Int) (p : P) : Signal :=
  fun i x => i < m ∨ (i = m ∧ x = exp p)

theorem tester_law (m : Int) (p : P) (bound : m < 3 ∨ m = 3 ∧ p = .z) :
    Law (tester m p) := by
  constructor
  · intro i x t q
    left
    unfold tester at t
    omega
  intro i x t pos trip
  rcases t with lt|⟨rfl,rfl⟩
  · omega
  rcases bound with lt|⟨_,e⟩
  · omega
  rw [e]
  rfl

theorem detect (h : Law R) (j : Int) (p : P) :
    Vertex R (tester (3-j) p) ↔ Avoid R j p := by
  constructor
  · rintro ⟨i,u,v,x,y,w⟩
    rcases y with lt|⟨eq,eq'⟩
    · exact lower h x (by omega) p
    have ev := Q.exp.inj eq'
    have := show i = j by omega
    subst i
    subst v
    exact ⟨u,x,w⟩
  rintro ⟨u,x,w⟩
  exact ⟨j,u,p,x,Or.inr ⟨rfl,rfl⟩,w⟩

theorem high_detect (h : Law R) : Avoid R 3 .a ↔ Can R 3 .z := by
  constructor
  · rintro ⟨p,x,_⟩
    exact floorTest h x ▸ x
  exact fun x => ⟨.z,x,by decide⟩

theorem readback (h : Law R) (s : Law S)
    (all : ∀ T, Law T → (Vertex R T ↔ Vertex S T)) : view R = view S := by
  have step (j : Int) (p : P) (bound : 3-j < 3 ∨ 3-j = 3 ∧ p = .z) :
      Avoid R j p = Avoid S j p :=
    propext ((detect h j p).symm.trans
      ((all _ (tester_law _ _ bound)).trans (detect s j p)))
  have t : Can R 3 .z = Can S 3 .z := by
    rw [← high_detect h,← high_detect s]
    exact step 3 .a (Or.inl (by decide))
  have k2 : Avoid R 2 = Avoid S 2 := funext fun p => step 2 p (Or.inl (by decide))
  have k1 : Avoid R 1 = Avoid S 1 := funext fun p => step 1 p (Or.inl (by decide))
  rw [view,view,t,k2,k1,step 0 .z (Or.inr ⟨by decide,rfl⟩)]

theorem vertex_exact (h : Law R) (s : Law S) :
    kind R = kind S ↔ ∀ T, Law T → (Vertex R T ↔ Vertex S T) := by
  rw [same h s]
  exact ⟨fun e _ g => congruent h s g e,readback h s⟩

end Xinghan.Marked.Contact
