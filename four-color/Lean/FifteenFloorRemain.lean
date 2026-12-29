import FifteenFloorOdd

/-!
将同答的人写成一张六面表下的所有旧记忆。把已经问过且全灭的单点题记成一列对偶边。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}

theorem obstruction (t : Tied g) : Wall g := by
  refine ⟨pack_le (tied_triple t) (by decide),?_⟩
  obtain ⟨h,d,i,j,m,a,b,p,q⟩ := t
  intro v f
  obtain ⟨x,r⟩ := a v (by omega)
  obtain ⟨y,s⟩ := b v (by omega)
  cases x
  · exact .inl ⟨h,follows i r,a,by omega⟩
  cases y
  · exact .inl ⟨d,follows j s,b,q⟩
  exact .inr ⟨h,d,follows i r,follows j s,m,a,b,p,q⟩

def remain (l : List Border) : Event :=
  fun x => decide (x.total=.b) && (l.all fun e => !(lamp (label e) x))

theorem left_in : remain l x=true ↔ x.total=.b ∧
    ∀ e∈l,lamp (label e) x=false := by
  simp [remain,List.all_eq_true]

theorem only_b (l : List Border) : Stratum .b (remain l) :=
  fun _ t => (left_in.mp t).1

theorem behind (a : Silent F l) : Holds (people F) (remain l) := by
  intro x u
  have k := lives.mp u
  exact left_in.mpr ⟨k.1,fun e m => (edge_read e k).trans (a e m)⟩

theorem price_field (F : Paint) : Costly 4 (people F) := by
  intro p k
  by_cases a : ∃ y,people F y=true
  · obtain ⟨y,i⟩ := a
    exact ⟨lamp (shape p) y,fun x j => covered (lives.mp j) (lives.mp i) p k⟩
  exact ⟨false,fun x i => (a ⟨x,i⟩).elim⟩

theorem add_single (h : shape p=label e) :
    remain (e::l)=branch (remain l) (shape p) false := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [left_in,branch,Bool.and_eq_true,decide_eq_true_eq,h,List.forall_mem_cons]
  grind

theorem different_mix {i : P} (a : mixed F i≠mixed G i) :
    Apart (people F) (people G) := by
  intro x u v
  exact a (((lives.mp u).2.1 i).symm.trans ((lives.mp v).2.1 i))

theorem unlike {u v : Face} (t : F u=F v) (a : G u≠G v) :
    Apart (people F) (people G) := by
  intro x m n
  obtain ⟨z,e⟩ := only_flip (lives.mp m) (lives.mp n)
  exact a (by rw [e,e,t])

theorem form (k : Silent F l) (a : Silent G l)
    (u : 3≤cards (people F)) (v : 2≤cards (people G))
    (m : Apart (people F) (people G)) : Tied (remain l) :=
  ⟨_,_,behind k,behind a,m,price_field _,price_field _,u,v⟩

end Xinghan.Marked.Listen.Hear.Floor
