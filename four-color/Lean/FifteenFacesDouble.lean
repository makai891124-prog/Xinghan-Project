import FifteenFacesSolve

/-!
两对相对面的取值不同时，核心的三种取值全都可行。第三对同号时恰有三种，不同时还要指定最后一个外侧的两种取值，恰有六种。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}


theorem solve_bit (a b c d : Bool) : ∃ t : Bool,(a ^^ (b ^^ (t ^^ c)))=d := by
  exact ⟨a ^^ (b ^^ (d ^^ c)),by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

theorem across_two (h : Fee.Flip i j k)
    (m : mixed F i=true) (n : mixed F j=true) (w : P)
    (u : side k t=mixed F k) : ∃ x,Shows F x ∧ x.core=w ∧ axis x k=t := by
  obtain ⟨d,v⟩ := solve_bit (side i w) true (side i t) (across F i)
  obtain ⟨e,l⟩ := solve_bit (side j w) true (side j t) (across F j)
  obtain ⟨r,f,g⟩ := interpolate h.1 e
  obtain ⟨s,p,q⟩ := interpolate h.1.symm d
  let x := assemble (entries i j r s t) w
  obtain ⟨a,b,c⟩ := three_writes h r s t w
  change axis x i=r at a
  change axis x j=s at b
  change axis x k=t at c
  refine ⟨x,complete h rfl ?_ ?_ ?_,rfl,c⟩
  · intro y
    rcases Fee.three_values h.1 h.2.1 h.2.2 y with t|t|t
    · rw [← t,a,f,m]
    · rw [← t,b,p,n]
    rw [← t,c,u]
  · rw [tally h,a,b,c,f,q]; exact v
  rw [tally (swap h),b,a,c,p,g]; exact l

def Fits (F : Paint) (x : State) (t : P) (k u : P) :=
  Shows F x ∧ x.core=t ∧ axis x k=u

def Exactly (g : State → Prop) := ∃ x,g x ∧ ∀ y,g y → y=x

theorem two_axes (h : Fee.Flip i j k)
    (m : mixed F i=true) (n : mixed F j=true) (w v : P) :
    Exactly (fun x => Fits F x w k v) ↔ side k v=mixed F k := by
  constructor
  · rintro ⟨x,⟨l,_,rfl⟩,_⟩
    exact l.2.1 _
  intro f
  obtain ⟨x,g,b,c⟩ := across_two h m n w f
  exact ⟨x,⟨g,b,c⟩,fun _ y => coords_unique h y.1 g (y.2.1.trans b.symm) (y.2.2.trans c.symm)⟩

theorem remaining (h : Fee.Flip i j k) (m : mixed F i=true) (n : mixed F j=true)
    (t : mixed F k=false) (w : P) : Exactly (fun x => Shows F x ∧ x.core=w) := by
  have u : side k k=mixed F k := by simp [side,t]
  obtain ⟨x,⟨l,f,_⟩,q⟩ := (two_axes h m n w k).mpr u
  exact ⟨x,⟨l,f⟩,fun _ y => q _ ⟨y.1,y.2,Trade.off ((y.1.2.1 _).trans t)⟩⟩

end Xinghan.Marked.Listen.Hear.Faces
