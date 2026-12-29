import FifteenFacesCover

/-!
固定一个参考面为零，其余五位直接编号。两个第 2 组输入对全部单点题同答当且仅当五位编号相同。每个非零编号都能写出。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}

structure Record where
  mate : Bool
  front : Bool
  back : Bool
  near : Bool
  far : Bool
  deriving DecidableEq, Repr

def zero : Record := ⟨false,false,false,false,false⟩

def attach (v : Record) : Paint
  | (.z,false) => false
  | (.z,true) => v.mate
  | (.b,false) => v.front
  | (.b,true) => v.back
  | (.a,false) => v.near
  | (.a,true) => v.far

def file (F : Paint) : Record :=
  ⟨F (.z,true), F (.b,false), F (.b,true), F (.a,false), F (.a,true)⟩

def read (x : State) := file (picture x)

theorem code (v : Record) : file (attach v)=v := rfl

theorem rooted (x : State) : picture x (.z,false)=false := rfl

theorem pull (a : F (.z,false)=false) : attach (file F)=F := by
  funext v
  rcases v with ⟨i,t⟩
  cases i <;> cases t <;> first | rfl | exact a.symm

theorem spelled (x : State) : attach (read x)=picture x := pull (rooted _)

theorem stamp (h : x.total=.b) : Shows (attach (read x)) x := by
  rw [spelled]; exact displays h

theorem unique_root (a : Shows F x) (b : Shows G y)
    (u : F (.z,false)=false) (v : G (.z,false)=false) (e : Same x y) : F=G := by
  obtain ⟨z,t⟩ := (same_iff a b).mp e
  have g := t (.z,false)
  rw [u,v,Bool.false_xor] at g
  funext j
  rw [t,← g,Bool.xor_false]

theorem dictionary (h : x.total=.b) (k : y.total=.b) :
    Same x y ↔ read x=read y := by
  constructor
  · intro u
    exact congrArg file (unique_root (displays h) (displays k) (rooted _) (rooted _) u)
  intro u
  have v := stamp h
  rw [u] at v
  exact fun p f => covered v (stamp k) p (by omega)

theorem root_agrees {v : Record} : Shows (attach v) x ↔ x.total=.b ∧ read x=v := by
  constructor
  · intro e
    have k := unique_root (displays e.1) e (rooted _) rfl (fun _ _ => rfl)
    exact ⟨e.1,(congrArg file k).trans (code _)⟩
  rintro ⟨i,rfl⟩
  exact stamp i

theorem empty_iff (v : Record) : Constant (attach v) ↔ v=zero := by
  constructor
  · rintro ⟨z,f⟩
    have h : false=z := f (.z,false)
    have q : attach v=attach zero := by
      funext t
      rw [f,← h]
      rcases t with ⟨i,u⟩
      cases i <;> cases u <;> rfl
    exact congrArg file q
  rintro rfl
  refine ⟨false,?_⟩
  rintro ⟨i,t⟩
  cases i <;> cases t <;> rfl

theorem onto (v : Record) : (∃ x,x.total=.b ∧ read x=v) ↔ v≠zero := by
  simp only [← root_agrees,detected,empty_iff]

end Xinghan.Marked.Listen.Hear.Faces
