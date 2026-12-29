import FifteenWindowLast

/-!
将安全条件翻译回一段段实际经历。若最多有 k 段，每段用一批卷，且每个匿名读数都与静态解释 X 相符，至少在一个非空段中，X 的目标读数必须真实出现。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

abbrev Segment := Schedule × Crowd

def history (V : List Segment) : Schedule := V.flatMap Prod.fst

def Looks (d : Nat) (X : Crowd) (V : List Segment) :=
  ∀ t∈V, t.1≠[] → Agree d t.1 X t.2

def Occurs (d : Nat) (X : Crowd) (V : List Segment) :=
  ∃ t∈V,t.1≠[] ∧ ∀ i<31,X i%d=t.2 i%d

theorem realize (h : Drift d X k L) :
    ∃ V : List Segment,V.length=k ∧ history V=L ∧ Looks d X V ∧ ¬Occurs d X V := by
  induction k generalizing L with
  | zero =>
    change L=[] at h
    subst L
    exact ⟨[],rfl,rfl,by simp [Looks],by simp [Occurs]⟩
  | succ k ih =>
    obtain ⟨P,S,rfl,a,v⟩ := h
    obtain ⟨V,t,r,b,w⟩ := ih v
    have q : ∃ Y,P≠[] → Agree d P X Y ∧ Differs d X Y := by
      rcases a with rfl|⟨Y,m⟩
      · exact ⟨X,fun j => (j rfl).elim⟩
      exact ⟨Y,fun _ => m⟩
    obtain ⟨Y,m⟩ := q
    refine ⟨(P,Y)::V,by simp [t],?_,?_,?_⟩
    · change P++history V=P++S
      rw [r]
    · intro p u f
      rcases List.mem_cons.mp u with rfl|y
      · exact (m f).1
      exact b _ y f
    rintro ⟨p,u,f,n⟩
    rcases List.mem_cons.mp u with rfl|y
    · obtain ⟨i,g,j⟩ := (m f).2
      exact j (n i g)
    exact w ⟨p,y,f,n⟩

theorem no_visit (V : List Segment) (a : Looks d X V) (h : ¬Occurs d X V) :
    Drift d X V.length (history V) := by
  induction V with
  | nil => rfl
  | cons t V ih =>
    refine ⟨t.1,history V,rfl,?_,?_⟩
    · by_cases u : t.1=[]
      · exact .inl u
      refine .inr ⟨t.2,a t List.mem_cons_self u,?_⟩
      apply Classical.byContradiction
      intro k
      apply h
      exact ⟨t,List.mem_cons_self,u,fun i w => Classical.byContradiction fun q => k ⟨i,w,q⟩⟩
    exact ih (fun _ g => a _ (List.mem_cons_of_mem _ g))
      (fun ⟨p,g,c,w⟩ => h ⟨p,List.mem_cons_of_mem _ g,c,w⟩)

theorem pad (h : Drift d X k L) (u : k≤n) : Drift d X n L := by
  induction u with
  | refl => exact h
  | step _ ih => exact ⟨[],_,rfl,.inl rfl,ih⟩

theorem observed : Safe d X k L ↔
    ∀ V : List Segment,V.length≤k → history V=L → Looks d X V → Occurs d X V := by
  constructor
  · intro h V u t a
    apply Classical.byContradiction
    intro w
    rw [← t] at h
    exact h (pad (no_visit V a w) u)
  intro a h
  obtain ⟨V,t,r,b,g⟩ := realize h
  exact g (a V (Nat.le_of_eq t) r b)

end Xinghan.Marked.Listen.Hear.Census.Window
