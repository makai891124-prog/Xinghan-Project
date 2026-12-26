import TwinRigidity
import SeamCount

/-!
# 两块之间 q 邻域的强制换位

q 的色名是 B。在 q 的每一个邻点，BC 投影已经能够区分 C 与其余可能色。
五步回返把旧 D 的指示量送到新 C。两块各有一份连续受阻的实现，
就能确定这两份实现的整张 q 邻域，并不需要两块等大。
-/

namespace Xinghan.Twin

open Xinghan.Reduction (Graph Supports cut)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport)
open Classical

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c d y z : V → Color} {u : V}

theorem split_rev (sd : Same (lanePin x l) c d) (two : Split G v x l c d) :
    Split G v x l d c :=
  fun y hy sy => (two y hy (fun i h => (sy i h).trans (sd i h))).symm

theorem q_not_b (hc : Good G v c) (ch : Chart (c ∘ x) p f)
    (edge : (cut G v).edge (x q) u) : c u ≠ f B :=
  fun h => hc _ _ edge ((show c (x q) = f B from ch.read q).trans h.symm)

theorem q_mask_c (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (edge : (cut G v).edge (x q) u) : c u = f C ↔ mask c u = (f B).1 := by
  constructor
  · intro eq
    exact (congrArg Prod.fst eq).trans pair.symm
  · intro eq
    have ne : f B ≠ f C := fun h => nomatch ch.separate h
    exact (Fixed.two_in_one_bit _ _ _ ne pair eq).resolve_left (q_not_b hc ch edge)

/-- 仅要求起点 c 在五个时刻受阻，另一块任选一份实现 d。 -/
theorem q_dc (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    (jam : Stuck5 G v x f c) (edge : (cut G v).edge (x q) u) :
    c u = f D ↔ d u = f C := by
  have m := lands_other w hs hc hd ch pair sd two (self_mem hc x l) jam
  obtain ⟨good,_,eq⟩ := (mem_block (laneSupport x l) hd).mp m
  have same := (Fixed.back5_valid w hs hc ch jam).2
  rw [← Fixed.back5_q_d_iff w hs hc ch jam edge,
    q_mask_c good (chart_of_same ch same) pair edge,q_mask_c hd (chart_of_same ch sd) pair edge,eq]

/-- 逐点的三种可能。 -/
theorem q_star (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    (jam : Stuck5 G v x f c) (jamd : Stuck5 G v x f d)
    (edge : (cut G v).edge (x q) u) :
    (c u = f A ∧ d u = f A) ∨ (c u = f C ∧ d u = f D) ∨ (c u = f D ∧ d u = f C) := by
  have chd := chart_of_same ch sd
  have rev : Same (lanePin x l) d c := fun i h => (sd i h).symm
  have dc := q_dc w hs hc hd ch pair sd two jam edge
  have cd := q_dc w hs hd hc chd pair rev (split_rev sd two) jamd edge
  by_cases g : c u = f C
  · exact .inr (.inl ⟨g,cd.mpr g⟩)
  by_cases a : c u = f D
  · exact .inr (.inr ⟨a,dc.mp a⟩)
  have only {k : Color} (nb : k ≠ f B) (ng : k ≠ f C) (na : k ≠ f D) : k = f A := by
    obtain ⟨i,h⟩ := Fixed.named ch k
    cases i with
    | A => exact h.symm
    | B => exact False.elim (nb h.symm)
    | C => exact False.elim (ng h.symm)
    | D => exact False.elim (na h.symm)
  exact .inl ⟨only (q_not_b hc ch edge) g a,
    only (q_not_b hd chd edge) (mt dc.mpr a) (mt cd.mp g)⟩

theorem q_flip (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    (jam : Stuck5 G v x f c) (jamd : Stuck5 G v x f d)
    (edge : (cut G v).edge (x q) u) :
    d u = Kempe.flip (f C) (f D) (c u) := by
  rcases q_star w hs hc hd ch pair sd two jam jamd edge with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have ac : f A ≠ f C := fun h => nomatch ch.separate h
    have ad : f A ≠ f D := fun h => nomatch ch.separate h
    simp [a,b,Kempe.flip,ac,ad]
  · rw [a,b,Kempe.flip_left]
  · rw [a,b,Kempe.flip_right]


/-- q 与 s 或 t 共有的邻点，在两份着色中都必须是 A。 -/
theorem q_shared (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    (jam : Stuck5 G v x f c) (jamd : Stuck5 G v x f d)
    (edge : (cut G v).edge (x q) u)
    (next : (cut G v).edge (x s) u ∨ (cut G v).edge (x t) u) :
    c u = f A ∧ d u = f A := by
  have chd := chart_of_same ch sd
  rcases q_star w hs hc hd ch pair sd two jam jamd edge with a|⟨a,k⟩|⟨a,k⟩
  · exact a
  · rcases next with es|et
    · exact False.elim (hc _ _ es ((show c (x s) = f C from ch.read s).trans a.symm))
    · exact False.elim (hd _ _ et ((show d (x t) = f D from chd.read t).trans k.symm))
  · rcases next with es|et
    · exact False.elim (hd _ _ es ((show d (x s) = f C from chd.read s).trans k.symm))
    · exact False.elim (hc _ _ et ((show c (x t) = f D from ch.read t).trans a.symm))

/-- 同块的两份受阻实现。从本块的第一位读出 C，从另一块的第一位读出 D，
    剩下的邻点只能是 A。因此同块的 q 邻域逐点固定。 -/
theorem q_stuck_equal (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    (my : y ∈ RimCell G v x l c) (mz : z ∈ RimCell G v x l c)
    (jy : Stuck5 G v x f y) (jz : Stuck5 G v x f z)
    (edge : (cut G v).edge (x q) u) : y u = z u := by
  have readD (a : V → Color) (m : a ∈ RimCell G v x l c) (jam : Stuck5 G v x f a) :
      a u = f D ↔ d u = f C := by
    obtain ⟨ha,sa,ma⟩ := (mem_block (laneSupport x l) hc).mp m
    have rev : Same (lanePin x l) a d := fun i h => (sd i h).trans (sa i h).symm
    have both : Split G v x l a d := fun g hg sg =>
      (two g hg (fun i h => (sg i h).trans (sa i h))).imp_left (fun eq => eq.trans ma.symm)
    exact q_dc w hs ha hd (chart_of_same ch sa) pair rev both jam edge
  have dd := (readD y my jy).trans (readD z mz jz).symm
  obtain ⟨hy,sy,ey⟩ := (mem_block (laneSupport x l) hc).mp my
  obtain ⟨hz,sz,ez⟩ := (mem_block (laneSupport x l) hc).mp mz
  have cc : y u = f C ↔ z u = f C := by
    rw [q_mask_c hy (chart_of_same ch sy) pair edge,
      q_mask_c hz (chart_of_same ch sz) pair edge,ey,ez]
  obtain ⟨a,h⟩ := Fixed.named ch (y u)
  cases a with
  | B => exact False.elim (q_not_b hy (chart_of_same ch sy) edge h.symm)
  | C => exact h.symm.trans (cc.mp h.symm).symm
  | D => exact h.symm.trans (dd.mp h.symm).symm
  | A =>
    obtain ⟨a,k⟩ := Fixed.named ch (z u)
    cases a with
    | A => exact h.symm.trans k
    | B => exact False.elim (q_not_b hz (chart_of_same ch sz) edge k.symm)
    | C => exact nomatch ch.separate (h.trans (cc.mpr k.symm))
    | D => exact nomatch ch.separate (h.trans (dd.mpr k.symm))


/-- 任意一组互不相同的自由位，若在 T 内逐位冻结，便把 T 的容量再压缩
    相应的二次幂。把任意新位串写到这些位上可注入原分块。 -/
theorem packing {E : V → V → Prop} {pin : V → Prop}
    (support : ∀ i, ¬ pin i → i ∈ l) (hc : Boundary.Proper E c)
    {T : List (V → Color)} (nd : T.Nodup) (ok : ∀ y ∈ T, Cell E pin c y)
    {L : List (Key E pin c)} (uniq : L.Nodup)
    (lock : ∀ y ∈ T, ∀ z ∈ T, ∀ i ∈ L, extract E pin c y i = extract E pin c z i) :
    T.length * 2 ^ L.length ≤ (block support E c).length := by
  let F := Key E pin c → Bool
  let mix := fun (a : (V → Color) × F) (i : Key E pin c) =>
    if i ∈ L then a.2 i else extract E pin c a.1 i
  let put := fun a => realize E pin c (mix a)
  let P := SeamCount.pairs T (Fixed.switchCube L)
  have inj : ∀ a ∈ P, ∀ b ∈ P, put a = put b → a = b := by
    rintro ⟨y,j⟩ hy ⟨z,k⟩ hz eq
    obtain ⟨my,mj⟩ := SeamCount.mem_pairs.mp hy
    obtain ⟨mz,mk⟩ := SeamCount.mem_pairs.mp hz
    have same := encoding_inj E pin c eq
    apply Prod.ext
    · have ext : extract E pin c y = extract E pin c z := by
        funext i
        by_cases m : i ∈ L
        · exact lock y my z mz i m
        · simpa [mix,m] using congrFun same i
      exact (recover hc (ok y my)).symm.trans
        ((congrArg (realize E pin c) ext).trans (recover hc (ok z mz)))
    · change j = k
      funext i
      by_cases m : i ∈ L
      · simpa [mix,m] using congrFun same i
      · exact (Fixed.cube_off mj m).trans (Fixed.cube_off mk m).symm
  have unique : (P.map put).Nodup :=
    inject_on_list (SeamCount.nd_pairs nd (Fixed.cube_nodup uniq)) put inj
  have sub : P.map put ⊆ block support E c := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact (mem_block support hc).mpr (valid hc _)
  have bound := unique.length_le_of_subset sub
  rw [List.length_map,SeamCount.pairs_length,Fixed.cube_length] at bound
  exact bound

/-- 选 L 个分别碰到 q 邻域的不同自由分量。每多一个这样的分量，
    同块全五步受阻的起点比例上界就再减半。 -/
theorem q_capacity (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    {L : List (Key (cut G v).edge (lanePin x l) c)} (uniq : L.Nodup)
    (near : ∀ i ∈ L, ∃ u, (cut G v).edge (x q) u ∧ i.val u) :
    Sieve.count (RimCell G v x l c) (Stuck5 G v x f) * 2 ^ L.length ≤
      (RimCell G v x l c).length := by
  have nd := block_nd (laneSupport x l) (cut G v).edge c
  let T := Sieve.restrictTo (RimCell G v x l c) (Stuck5 G v x f)
  have ok : ∀ y ∈ T, Cell (cut G v).edge (lanePin x l) c y :=
    fun y m => (mem_block (laneSupport x l) hc).mp (Clauses.mem_restrict.mp m).1
  refine packing (laneSupport x l) hc (T := T) (nd.filter _) ok uniq ?_
  intro y my z mz i hi
  obtain ⟨a,e,sub⟩ := near i hi
  obtain ⟨m,jy⟩ := Clauses.mem_restrict.mp my
  obtain ⟨n,jz⟩ := Clauses.mem_restrict.mp mz
  have eq := q_stuck_equal w hs hc hd ch pair sd two m n jy jz e
  have val := bit_at hc (ok y my) a
  have val' := bit_at hc (ok z mz) a
  simp only [tag_of_mem i sub,BitFiber.read,difference,eq] at val
  simp only [tag_of_mem i sub,BitFiber.read,difference] at val'
  exact val.trans val'.symm

end Xinghan.Twin
