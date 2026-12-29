import FifteenTurnMany

/-!
接回真实试验。把原来的一人从人群中删去，逐人不增加费用的关系仍然成立。这让五问下界可以用于任意能完成任务的有限单点决策树。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {x y : State} {s : Physical}

def Served (s : Physical) := Task.Single s ∧ Wins s
def realBill (s : Physical) (x y : State) := Mean.total s+minutes s y-minutes s x
def realSum (U : List Physical) (x y : State) := (U.map (fun s => realBill s x y)).sum

theorem indicator (x y : State) : Hear.single x y=if x=y then 1 else 0 := by
  obtain ⟨xa,xb,c,d,e⟩ := x
  obtain ⟨g,h,j,k,m⟩ := y
  by_cases p : xa=g
  · subst g
    by_cases q : xb=h
    · subst h
      by_cases r : c=j
      · subst j
        by_cases s : d=k
        · subst k; simp [Hear.single,delta,yes]
        simp [Hear.single,delta,yes,s]
      simp [Hear.single,delta,yes,r]
    simp [Hear.single,delta,yes,q]
  simp [Hear.single,delta,yes,p]

theorem removes (x : State) (c : Int) : all (fun z => c*Hear.single x z)=c := by
  unfold all
  simp only [four_scale]
  rw [tri_scale]
  change c*all (Hear.single x)=c
  rw [one_full,Int.mul_one]

theorem delete_point {f g : Fn} (a : ∀ z,f z≤g z) (x : State) :
    all f-f x≤all g-g x := by
  have p : all (fun z => f z+g x*Hear.single x z)≤
      all (fun z => g z+f x*Hear.single x z) := by
    apply all_step
    intro z
    rw [indicator]
    by_cases t : x=z
    · subst z; simp [Int.add_comm]
    simpa [t] using a z
  rw [all_add,all_add,removes,removes] at p
  omega

theorem reduce (u : Served s) : ∃ l,Good l ∧
    ∀ x y,realBill (Prior.halt l) x y≤realBill s x y := by
  obtain ⟨l,d,v,_,_,r⟩ := Prior.speedup u.1 u.2
  have a (z : State) : minutes (Prior.halt l) z≤minutes s z := by
    rw [minutes,minutes]
    split
    next h => exact Int.ofNat_le.mpr (r (fill z) (by rwa [Task.Second,saved]))
    exact Int.le_refl _
  refine ⟨l,⟨d,v⟩,?_⟩
  intro x y
  have m := delete_point a x
  have := a y
  unfold realBill Mean.total
  omega

theorem stoppable (h : Good l) : Served (Prior.halt l) :=
  ⟨one_per_stop (Prior.all_one _),Prior.wins_halt h.2⟩

theorem on_person (a : x.total=.b) (p : picture x=faceAt i) (h : Good l) :
    minutes (Prior.halt l) x=steps l i := by
  rw [minutes,ite_eq_left a,Prior.observed,saved,paid a p h.1]

theorem exchange (a : x.total=.b) (p : picture x=faceAt i)
    (b : y.total=.b) (q : picture y=faceAt j) (h : Good l) :
    realBill (Prior.halt l) x y=charge l i j := by
  rw [realBill,on_person a p h,on_person b q h]
  rfl

end Xinghan.Marked.Listen.Hear.Census.Turn
