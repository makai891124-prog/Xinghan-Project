import OrbitCK

/-!
# 四个截面的真实双色路

固定端点 1、3，让各截面按自己的两个端点色决定哪些点可走。
正面证据是一条给定的路，反面证据是含起点而不含终点的封闭集。
对后者只需逐边核对，结论对任意长度、允许回头的行走都成立。
-/

namespace Xinghan.Corona

open Xinghan.Kempe (Walk Two)

def snap0 := f0
def snap5 := spin f1
def snap10 := spin (spin f2)
def snap15 := spin (spin (spin f3))
def snapshots := [snap0,snap5,snap10,snap15]

def BC (z : Frame) (i : V) : Prop := Two z.c (z.c 1) (z.c 3) i

local instance (z : Frame) : DecidablePred (BC z) := by
  intro i
  unfold BC Two
  infer_instance

theorem fixed_ends : ∀ z ∈ snapshots, z.q = 1 ∧ z.s = 3 := by
  unfold snapshots
  decide

theorem witnessed (z : Frame) (xs : List V)
    (h : strand z.c (z.c 1) (z.c 3) 1 xs = true) (m : (3 : V) ∈ xs) :
    Walk E (BC z) 1 3 :=
  strand_reach _ _ _ _ _ h _ (.tail _ m)

theorem four_routes : ∀ z ∈ snapshots, Walk E (BC z) 1 3 := by
  simp only [snapshots,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  exact ⟨witnessed _ [5,9,13,15,11,7,3] (by decide) (by decide),
    witnessed _ [6,11,15,14,9,8,3] (by decide) (by decide),
    witnessed _ [5,10,11,7,3] (by decide) (by decide),
    witnessed _ [6,11,12,8,3] (by decide) (by decide)⟩

/-- 归纳证明所有合法行走都留在给出的割的一侧。 -/
theorem sealed_cut {F : V → V → Prop} {P : V → Prop}
    (rev : ∀ {i j}, F i j → F j i) (left : List V)
    (start : (1 : V) ∈ left) (stop : (3 : V) ∉ left)
    (closed : ∀ i ∈ left, ∀ j, F i j → P j → j ∈ left) :
    ¬ Walk F P 1 3 := by
  have stay : ∀ k, Walk F P 1 k → k ∈ left := by
    intro k path
    induction path with
    | start => exact start
    | step _ e ok ih => exact closed _ ih _ (e.elim id rev) ok
  exact fun path => stop (stay _ path)

theorem through_11 : ∀ z ∈ snapshots, ¬ Walk E (fun i => BC z i ∧ i ≠ 11) 1 3 := by
  simp only [snapshots,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  refine ⟨sealed_cut symm [1,5,9,13,15] ?_ ?_ ?_,
    sealed_cut symm [1,6] ?_ ?_ ?_,
    sealed_cut symm [1,5,10,9,13] ?_ ?_ ?_,
    sealed_cut symm [1,6] ?_ ?_ ?_⟩
  all_goals decide

def NoCommon (z w : Frame) : Prop :=
  ¬ Walk E (fun i => BC z i ∧ BC w i) 1 3

theorem no_joint_list : snapshots.Pairwise NoCommon := by
  simp only [snapshots,List.pairwise_cons,List.forall_mem_cons,List.Pairwise.nil,
    List.not_mem_nil,false_implies,implies_true,and_true,NoCommon]
  refine ⟨⟨sealed_cut symm [1] ?_ ?_ ?_,
      sealed_cut symm [1,5,9,13] ?_ ?_ ?_,sealed_cut symm [1] ?_ ?_ ?_⟩,
    ⟨sealed_cut symm [1] ?_ ?_ ?_,sealed_cut symm [1,6,11] ?_ ?_ ?_⟩,
    sealed_cut symm [1] ?_ ?_ ?_⟩
  all_goals decide

theorem no_joint_reverse {z w : Frame} (h : NoCommon z w) : NoCommon w z := by
  have eq : (fun i => BC w i ∧ BC z i) = (fun i => BC z i ∧ BC w i) :=
    funext fun _ => propext And.comm
  unfold NoCommon
  rw [eq]
  exact h

theorem snapshots_distinct : snapshots.Nodup := by
  apply List.Pairwise.imp_of_mem _ no_joint_list
  intro z w hz _ h eq
  subst w
  unfold NoCommon at h
  simp only [and_self] at h
  exact h (four_routes z hz)

/-- 不同截面没有共同的 1 到 3 双色路，允许两截面的颜色名称完全不同。 -/
theorem no_joint {z w : Frame} (hz : z ∈ snapshots) (hw : w ∈ snapshots)
    (ne : z ≠ w) : NoCommon z w := by
  suffices anyList : ∀ l : List Frame, l.Pairwise NoCommon → z ∈ l → w ∈ l → NoCommon z w
    from anyList snapshots no_joint_list hz hw
  intro l pw a b
  induction l with
  | nil => cases a
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp a with zu|zt
    · subst u
      exact head w ((List.mem_cons.mp b).resolve_left (Ne.symm ne))
    · rcases List.mem_cons.mp b with wu|wt
      · subst u
        exact no_joint_reverse (head z zt)
      · exact ih tail zt wt

/-! ## 共用一条边与共用整条路 -/

def without (a b i j : V) : Prop :=
  E i j ∧ ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a)

local instance (a b : V) : DecidableRel (without a b) := by
  intro i j
  unfold without
  infer_instance

theorem without_symm (a b : V) {i j : V} (e : without a b i j) : without a b j i :=
  ⟨symm e.1,fun h => e.2.2 h.symm,fun h => e.2.1 h.symm⟩

def Mandatory (z : Frame) (a b : V) : Prop :=
  E a b ∧ BC z a ∧ BC z b ∧ ¬ Walk (without a b) (BC z) 1 3

theorem necessary {a b : V} {z : Frame} (left : List V)
    (used : E a b ∧ BC z a ∧ BC z b) (start : (1 : V) ∈ left) (stop : (3 : V) ∉ left)
    (closed : ∀ i ∈ left, ∀ j, without a b i j → BC z j → j ∈ left) :
    Mandatory z a b :=
  ⟨used.1,used.2.1,used.2.2,sealed_cut (without_symm a b) left start stop closed⟩

/-- 三对截面分别共享一条必经边。 -/
theorem shared_necessary :
    (Mandatory snap0 11 15 ∧ Mandatory snap5 11 15) ∧
    (Mandatory snap0 1 5 ∧ Mandatory snap10 1 5) ∧
    (Mandatory snap5 1 6 ∧ Mandatory snap15 1 6) := by
  refine ⟨⟨necessary [1,5,9,13,15] ?_ ?_ ?_ ?_,necessary [1,6,11] ?_ ?_ ?_ ?_⟩,
    ⟨necessary [1] ?_ ?_ ?_ ?_,necessary [1] ?_ ?_ ?_ ?_⟩,
    ⟨necessary [1] ?_ ?_ ?_ ?_,necessary [1] ?_ ?_ ?_ ?_⟩⟩
  all_goals decide

def NoSharedEdge (z w : Frame) : Prop :=
  ∀ i j : V, E i j → BC z i → BC w i → BC z j → BC w j → False

/-- 其余三对截面的两个双色子图连一条边都不共用。 -/
theorem no_shared_edge :
    NoSharedEdge snap0 snap15 ∧ NoSharedEdge snap5 snap10 ∧ NoSharedEdge snap10 snap15 := by
  unfold NoSharedEdge
  constructor
  · decide
  · constructor <;> decide

/-! ## 除去两个端点，11 是唯一共同必经点 -/

theorem marked_strand (c : V → Color) (a b : Color) (i : V) (xs : List V)
    (ok : strand c a b i xs = true) (P : V → Prop) (inside : ∀ y ∈ i :: xs, P y) :
    ∀ j ∈ i :: xs, Walk E (fun y => Two c a b y ∧ P y) i j := by
  induction xs generalizing i with
  | nil =>
    intro j hj
    obtain rfl := List.eq_of_mem_singleton hj
    exact .start ⟨by simpa [strand,Two] using ok, inside _ List.mem_cons_self⟩
  | cons k xs ih =>
    simp only [strand,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    have start : Walk E (fun y => Two c a b y ∧ P y) i i :=
      .start ⟨ok.1.1,inside i List.mem_cons_self⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | tail
    · exact start
    · have rest := ih k ok.2 (fun y hy => inside _ (List.mem_cons_of_mem _ hy)) j tail
      exact (start.step (.inl ok.1.2) rest.begins).append rest

theorem must_on_strand {z : Frame} {k : V} (xs : List V)
    (ok : strand z.c (z.c 1) (z.c 3) 1 xs = true) (last : (3 : V) ∈ xs)
    (must : ¬ Walk E (fun i => BC z i ∧ i ≠ k) 1 3) : k ∈ 1 :: xs := by
  apply Classical.byContradiction
  intro absent
  exact must (marked_strand _ _ _ _ _ ok (fun y => y ≠ k)
    (fun y hy e => absent (e ▸ hy)) 3 (.tail _ last))

theorem common_vertices (k : V) :
    (∀ z ∈ snapshots, ¬ Walk E (fun i => BC z i ∧ i ≠ k) 1 3) ↔
      k = 1 ∨ k = 3 ∨ k = 11 := by
  constructor
  · intro h
    have mx := must_on_strand [5,10,11,7,3] (by decide) (by decide)
      (h snap10 (by simp [snapshots]))
    have my := must_on_strand [6,11,12,8,3] (by decide) (by decide)
      (h snap15 (by simp [snapshots]))
    have both : ∀ i : V, i ∈ [1,5,10,11,7,3] → i ∈ [1,6,11,12,8,3] →
        i = 1 ∨ i = 3 ∨ i = 11 := by decide
    exact both k mx my
  · rintro (rfl | rfl | rfl) z hz path
    · exact path.begins.2 rfl
    · exact path.ends.2 rfl
    · exact through_11 z hz path

end Xinghan.Corona
