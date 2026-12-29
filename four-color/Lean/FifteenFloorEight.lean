import FifteenFloorCost

/-!
八点不够。廉价同答的三人和不相交的另一对，第一问若廉价，留下整批三人。若昂贵，两个分支各最多再用四点，放不下五人。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}

theorem tied_triple (t : Tied g) : Pack g 3 := by
  obtain ⟨h,d,i,_,_,u,_,a,_⟩ := t
  exact ⟨h,i,u,a⟩

theorem no_spare (e : exact g s) (w : worst fee s≤4) (u : PaidOnly g)
    (i : Holds h g) (j : Holds d g) (a : Apart h d)
    (k : Costly 4 h) (m : Costly 4 d) :
    (2≤cards h → cards h+cards d≤2) ∧ (2≤cards d → cards h+cards d≤2) := by
  have c := sub_sum i j a
  constructor
  · exact fun p => Int.le_trans c (first_four e w u ⟨h,i,k,p⟩)
  exact fun p => Int.le_trans c (first_four e w u ⟨d,j,m,p⟩)

theorem ninth (e : exact g s) (u : PaidOnly g) (t : Tied g) :
    9≤worst fee s := by
  induction s with
  | stop =>
    have i := leaf e
    have j := pack_big (tied_triple t)
    omega
  | fork p k ih =>
    rw [worst]
    by_cases f : fee p=0
    · have i := ih false (use_sub (skip u f) (less e false))
      omega
    by_cases a : fee p<4
    · obtain ⟨z,h⟩ := carry (tied_triple t) a
      have b := pack_price (n:=1) (less e z) h (by decide)
      cases z <;> omega
    apply Nat.le_of_not_gt
    intro b
    obtain ⟨h,d,i,j,c,r,l,t1,t2⟩ := t
    have cut (z : Bool) := no_spare (less e z) (by cases z <;> omega)
      (under u _ _) (follow i _ z) (follow j _ z)
      (avoid c _ z) (costly_sub r _ _) (costly_sub l _ _)
    have left := cut false
    have right := cut true
    rw [divided h (shape p)] at t1
    rw [divided d (shape p)] at t2
    have pos (m : Event) : 0≤cards m := by
      show 0≤all _
      have f : all (fun _ => 0)=0 := rfl
      rw [← f]
      apply all_step
      intro x
      cases m x <;> decide
    have := pos (branch h (shape p) false)
    have := pos (branch h (shape p) true)
    have := pos (branch d (shape p) false)
    have := pos (branch d (shape p) true)
    omega

end Xinghan.Marked.Listen.Hear.Floor
