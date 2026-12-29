import FifteenFloorMajority

/-!
第一组收过的全灭题从零问到两问，分别留下 81、至少 41、至少 14 份记忆。收过至多一问时，这一组前后合计至少要十四点。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {U V A : List Probe} {r : P} {k : Bool → Physical}

theorem cons_left (u : (shape p).total=r) :
    shard r (p::U)=branch (shard r U) (shape p) false := by
  funext x
  by_cases y : x.total=r
  · simp [shard,branch,Fee.tests,unlit,lamp,y,u,Bool.and_comm]
  simp [shard,branch,y]

theorem cons_inside (u : (shape p).total=r) (m : inside r U) :
    inside r (p::U) := by
  intro q i
  rcases List.mem_cons.mp i with rfl|i
  · exact u
  exact m q i

theorem add_left (u : (shape p).total=r) (m : Holds (shard r U) g) :
    Holds (shard r (p::U)) (branch g (shape p) false) := by
  rw [cons_left u]
  exact follow m _ _

theorem first_card (r : P) : cards (shard r [])=81 := by
  rw [population];rfl

theorem small_card (r : P) (u : U.length<2) : 41≤cards (shard r U) := by
  rw [population]; exact (dark_bound r (Fee.tests U)).2.1 (by simpa [Fee.tests])

theorem second_card (r : P) (u : U.length≤2) : 14≤cards (shard r U) := by
  by_cases h : U.length<2
  · have := small_card r h; omega
  rw [population]; exact (dark_bound r (Fee.tests U)).2.2 (by simp [Fee.tests]; omega)

theorem one_needed (a : exact (shard .a U) s) (t : U.length≤2) :
    8≤worst fee s :=
  price_one a (layer _ _) (second_card _ t)

theorem one_tall (a : exact (shard .a U) s) (t : U.length<2) :
    14≤2*U.length+worst fee s := by
  apply Nat.le_of_not_gt
  intro f
  by_cases h : U.length=0
  · have i := scaled (n:=6) a (one_layer (layer _ _)) (by omega)
    rw [List.length_eq_zero_iff.mp h,first_card] at i
    exact (by decide : ¬(81:Int)≤2^6) i
  have k := scaled (n:=5) a (one_layer (layer _ _)) (by omega)
  have u := small_card P.a t
  have v : (2:Int)^5=32 := rfl
  omega

end Xinghan.Marked.Listen.Hear.Floor
