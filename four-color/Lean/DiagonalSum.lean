import Sieve
import Orbit

/-!
# 五条对角线的计数差额

同色对角线两两不共端点。因此每份状态贡献一或二，
多出来的恰是具有两次复用的那些状态。求和时允许清单有重复。
-/
namespace Xinghan.Fixed

open Xinghan.Reduction (Graph cut Supports DoubleUse)
open Xinghan.Shadow (Seat next Merge Double)
open Xinghan.Shadow.Seat
open Xinghan.Sieve (first count restrictTo)
open Classical

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}

def diagonals : List Seat := [p,q,r,s,t]

def mergeAt (x : Seat → V) (i : Seat) (z : State G v l) : Prop :=
  Merge (z.val ∘ x) i

theorem mem_diagonals (i : Seat) : i ∈ diagonals := by cases i <;> simp [diagonals]

theorem diagonals_nd : diagonals.Nodup := by simp [diagonals]

theorem mem_accepted (u : Shadow.Word) (i : Seat) :
    i ∈ restrictTo diagonals (Merge u) ↔ Merge u i := by
  simp [restrictTo,mem_diagonals]

theorem step_two_inj {i j : Seat} (h : next (next i) = next (next j)) : i = j :=
  (Shadow.cycle i).symm.trans
    ((congrArg (fun x => next (next (next x))) h).trans (Shadow.cycle j))

/-- 以 i 和 i+2 为起点的两对若都同色，i 与 i+4 就是同色的圈邻点。 -/
theorem cannot_share (w : Wheel G v x) (z : State G v l) {i : Seat}
    (h : mergeAt x i z) : ¬ mergeAt x (next (next i)) z := by
  intro again
  have diff := z.property.1 _ _ (w.edge (next (next (next (next i)))))
  rw [Shadow.cycle] at diff
  exact diff (Eq.symm (Eq.trans h again))

/-- 同色对角线的所有起点和终点合起来，仍是五个位置的无重复子集。 -/
theorem at_most_two (w : Wheel G v x) (z : State G v l) :
    count diagonals (Merge (z.val ∘ x)) ≤ 2 := by
  let L := restrictTo diagonals (Merge (z.val ∘ x))
  let dst := fun i => next (next i)
  have firsts : L.Nodup := diagonals_nd.filter _
  have lasts : (L.map dst).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {_ _} ne eq => ne (step_two_inj eq)) firsts)
  have nd : (L ++ L.map dst).Nodup := by
    refine List.nodup_append.mpr ⟨firsts,lasts,?_⟩
    intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    subst a
    exact cannot_share w z ((mem_accepted _ _).mp hi) ((mem_accepted _ _).mp ha)
  have le := nd.length_le_of_subset (show L ++ L.map dst ⊆ diagonals from
    fun {_} _ => mem_diagonals _)
  rw [List.length_append,List.length_map,show diagonals.length = 5 from rfl] at le
  change L.length ≤ 2
  omega

theorem row_sum (w : Wheel G v x) (z : State G v l) :
    count diagonals (Merge (z.val ∘ x)) =
      1 + (if Double (z.val ∘ x) then 1 else 0) := by
  let L := restrictTo diagonals (Merge (z.val ∘ x))
  have mem := mem_accepted (z.val ∘ x)
  change L.length = _
  split
  next yes =>
    obtain ⟨i,j,ne,hi,hj⟩ := yes
    have sub : [i,j] ⊆ L := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|single
      · exact (mem _).mpr hi
      · exact List.eq_of_mem_singleton single ▸ (mem _).mpr hj
    exact Nat.le_antisymm (at_most_two w z)
      ((show [i,j].Nodup by simp [ne]).length_le_of_subset sub)
  next no =>
    obtain ⟨i,hi⟩ := has_merge w z.property.1
    have pos := List.length_pos_of_mem ((mem i).mpr hi)
    have sub : L ⊆ [i] := by
      intro j hj
      apply List.mem_singleton.mpr
      exact Classical.byContradiction (fun ne => no ⟨j,i,ne,(mem j).mp hj,hi⟩)
    have nd : L.Nodup := diagonals_nd.filter _
    exact Nat.le_antisymm (nd.length_le_of_subset sub) pos

theorem count_add_row {X : Type} (z : X) (u : List X) (P : X → Prop) :
    count (z :: u) P = (if P z then 1 else 0) + count u P := by
  by_cases hz : P z <;> simp [count,restrictTo,hz,Nat.add_comm]

theorem first_add_row {X I : Type} (z : X) (u : List X) (L : List I) (M : I → X → Prop) :
    first (z :: u) L M = count L (fun i => M i z) + first u L M := by
  induction L with
  | nil => simp [first,count,restrictTo]
  | cons i L ih =>
    rw [Sieve.first_cons,Sieve.first_cons,count_add_row,ih,count_add_row]
    omega

/-- 任意清单的精确恒等式。空清单或重复状态也允许。 -/
theorem diagonal_sum (w : Wheel G v x) (all : List (State G v l)) :
    first all diagonals (mergeAt x) =
      all.length + count all (fun z => Double (z.val ∘ x)) := by
  induction all with
  | nil => simp [first,diagonals,count,restrictTo]
  | cons z tail ih =>
    rw [first_add_row,ih,List.length_cons,count_add_row]
    have row : count diagonals (fun i => mergeAt x i z) =
        1 + (if Double (z.val ∘ x) then 1 else 0) := row_sum w z
    rw [row]
    omega

theorem positive_count {X : Type} (all : List X) (P : X → Prop) :
    0 < count all P ↔ ∃ z ∈ all, P z := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have zero : count all P = 0 := Sieve.count_none (fun z hz yes => no ⟨z,hz,yes⟩)
    omega
  · rintro ⟨z,hz,yes⟩
    apply List.length_pos_of_mem (a := z)
    exact List.mem_filter.mpr ⟨hz,decide_eq_true yes⟩

/-- 若已经留出一色，则沿环一定可见两次复用。把任一合并对准 p、r；
    如果它是唯一的合并，p、q、s、t 就是四个异色点。 -/
theorem double_of_spare (w : Wheel G v x) (z : State G v l)
    {k : Boundary.Color} (spare : ∀ i, z.val (x i) ≠ k) :
    Double (z.val ∘ x) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hi⟩ := has_merge w z.property.1
  let y := pos x i
  have near (j) : z.val (y j) ≠ z.val (y (next j)) := z.property.1 _ _ ((w.view i).edge j)
  have other (j : Seat) (ne : j ≠ p) : z.val (y j) ≠ z.val (y (next (next j))) := by
    intro eq
    have apart : Shadow.atSeat i j ≠ i := by
      intro same
      have same' : Shadow.atSeat i j = Shadow.atSeat i p := same
      have := congrArg (Shadow.atSeat (Shadow.back i)) same'
      rw [Shadow.undo,Shadow.undo] at this
      exact ne this
    apply no
    refine ⟨_,_,apart,?_,hi⟩
    unfold Merge
    rw [Shadow.next_at,Shadow.next_at]
    exact eq
  have same : z.val (y p) = z.val (y r) := hi
  have diff : Kempe.Distinct z.val (y p) (y q) (y s) (y t) :=
    ⟨near p,fun e => near r (same.symm.trans e),(near t).symm,
      other q (fun h => nomatch h),(other t (fun h => nomatch h)).symm,near s⟩
  rcases diff.covers k with a | b | c | d
  · exact spare _ a.symm
  · exact spare _ b.symm
  · exact spare _ c.symm
  · exact spare _ d.symm

/-- 不完整清单能给正向见证，不能用来推出不存在。 -/
theorem excess_wins (w : Wheel G v x) (all : List (State G v l))
    (more : all.length < first all diagonals (mergeAt x)) : DoubleUse G v := by
  rw [diagonal_sum w all] at more
  have seen : 0 < count all (fun z => Double (z.val ∘ x)) := by omega
  obtain ⟨z,_,two⟩ := (positive_count _ _).mp seen
  apply Classical.byContradiction
  intro bad
  exact Shadow.never_double _ ⟨_,_,actual w bad z⟩ two

/-- 对完整清单，五个单合并次数之和超过清单长度，当且仅当中心可补。
    正向不依赖清单的完备性，反向使用它来找包含全图着色限制的那一项。 -/
theorem diagonal_iff (w : Wheel G v x) (hs : Supports (cut G v) l)
    {all : List (State G v l)} (total : ∀ z, z ∈ all) :
    all.length < first all diagonals (mergeAt x) ↔ DoubleUse G v := by
  refine ⟨excess_wins w all,?_⟩
  intro yes
  obtain ⟨c,hc⟩ := (Reduction.double_iff w.rim rfl).mp yes
  let d := fun i => if i ∈ l then c i else (false,false)
  have inside (i) (h : i ∈ l) : d i = c i := ite_eq_left h
  have gd : Good G v d := by
    intro i j e
    rw [inside i (hs.2 _ _ e).1,inside j (hs.2 _ _ e).2]
    exact hc _ _ e.1
  let z : State G v l := ⟨d,gd,fun i h => ite_eq_right h⟩
  have more : Double (z.val ∘ x) := by
    apply double_of_spare w z (k := c v)
    intro i
    change d (x i) ≠ c v
    rw [inside _ (in_table w hs i)]
    exact Ne.symm (hc _ _ (w.spoke i))
  rw [diagonal_sum w]
  exact Nat.lt_add_of_pos_right
    ((positive_count all (fun a => Double (a.val ∘ x))).mpr ⟨z,total z,more⟩)

end Xinghan.Fixed
