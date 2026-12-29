import FifteenFareTwins

/-!
两对互不相交的输入能强迫余下费用至少七点。两组三人则至少十点。用一个标签区分两组，有三份不同的加权输入就足够。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}

theorem unit_indicator (a x : State) : Hear.single a x=if a=x then 1 else 0 := by
  obtain ⟨i,j,k,l,t⟩ := a
  obtain ⟨u,v,w,q,o⟩ := x
  simp only [Hear.single,delta,yes,State.mk.injEq,decide_eq_true_eq]
  by_cases a : i=u <;> by_cases c : j=v <;> by_cases d : k=w <;> by_cases e : l=q <;>
    by_cases f : t=o <;> simp [a,c,d,e,f]

theorem at_least_three (i : g a=true) (j : g b=true) (k : g c=true)
    (u : a≠b) (v : a≠c) (w : b≠c) : 3≤cards g := by
  have e : all (fun x => Hear.single a x + Hear.single b x + Hear.single c x)=3 := by
    rw [all_add,all_add,one_full,one_full,one_full]; rfl
  rw [← e]
  apply all_step
  intro x
  rw [unit_indicator,unit_indicator,unit_indicator]
  by_cases h : a=x
  · subst x; simp [u.symm,v.symm,i,yes]
  by_cases l : b=x
  · subst x; simp [u,w.symm,j,yes]
  by_cases m : c=x
  · subst x; simp [v,w,k,yes]
  simp [h,l,m,yes]
  split <;> decide

def Duplicates (g : Event) (s : Physical) (m : Nat) (tag : State → Prop) :=
  ∃ a b, twice g s m a=true ∧ twice g s m b=true ∧ a≠b ∧ tag a ∧ tag b

theorem four_tickets {f : State → Prop} (i : Duplicates g s m f)
    (j : Duplicates g s m (fun x => ¬f x)) : 3≤cards (twice g s m) := by
  obtain ⟨a,b,u,v,w,p,q⟩ := i
  obtain ⟨c,_,t,_,_,r,_⟩ := j
  exact at_least_three u v t w (fun e => r (e ▸ p)) (fun e => r (e ▸ q))

def Link (g : Event) (f : State → Prop) :=
  ∃ a b,g a=true ∧ g b=true ∧ a≠b ∧ Twins a b ∧ f a ∧ f b

def Cluster (g : Event) (f : State → Prop) :=
  ∃ a b c,g a=true ∧ g b=true ∧ g c=true ∧ a≠b ∧ a≠c ∧ b≠c ∧
    Twins a b ∧ Twins a c ∧ f a ∧ f b ∧ f c

def Paired (g : Event) := ∃ f, Link g f ∧ Link g (fun x => ¬f x)
def Packed (g : Event) := ∃ f, Cluster g f ∧ Cluster g (fun x => ¬f x)

theorem pair_ticket {f : State → Prop} (e : exact g s) (h : Link g f) :
    Duplicates g s 1 f := by
  obtain ⟨a,b,i,j,k,l,p,q⟩ := h
  exact ⟨a,b,by simp [twice,i,first_charge e i j k l],
    by simp [twice,j,first_charge e j i k.symm (reciprocal l)],k,p,q⟩

theorem pack_ticket {f : State → Prop} (e : exact g s) (h : Cluster g f) :
    Duplicates g s 2 f := by
  obtain ⟨a,b,c,i,j,k,l,u,v,w,z,p,q,r⟩ := h
  have aux {a b : State} (i : g a=true) (j : g b=true) (k : a≠b)
      (p : f a) (q : f b) (w : costly s a b) : Duplicates g s 2 f :=
    ⟨a,b,by simp [twice,i,w.1],by simp [twice,j,w.2],k,p,q⟩
  rcases second_charge e i j k l u v w z with t|t|t
  · exact aux i j l p q t
  · exact aux i k u p r t
  exact aux j k v q r t

theorem pair_limit (e : exact g s) (u : Stratum .b g) (d : depth s≤4)
    (h : 14≤cards g) (t : Paired g) : 7≤worst fee s := by
  obtain ⟨_,i,j⟩ := t
  have f := four_tickets (pair_ticket e i) (pair_ticket e j)
  apply Classical.byContradiction
  intro k
  have a := scarce (m:=1) e u d (by omega) h
  omega

theorem pack_limit (e : exact g s) (u : Stratum .b g) (d : depth s≤4)
    (h : 14≤cards g) (t : Packed g) : 10≤worst fee s := by
  obtain ⟨_,i,j⟩ := t
  have f := four_tickets (pack_ticket e i) (pack_ticket e j)
  apply Classical.byContradiction
  intro k
  have a := scarce (m:=2) e u d (by omega) h
  omega

end Xinghan.Marked.Listen.Hear.Fee
