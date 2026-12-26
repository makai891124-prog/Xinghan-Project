import SharedBranch

/-!
# 空间相接、时间回返与交叉差分

保留一般的有向面表假设。最后的量词是先选两对及真实读数顶点，
再任取起点。若有一位与每个候选搭档都能各自找到例外背景，
即使这些背景各不相同，也足以推出 DoubleUse。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {L : List (K G v x l c)}
  {j : K G v x l c}

open Xinghan.Ten (Time Stamp stamp Sparse Avoid Pair Clock recent Follows)
variable {y r w : V} {U W X Y Z : Stamp}

variable {a b d e : V}

open Xinghan.CoherentTrap (Edge fire)
variable {T : Bits G v x l c → Prop}

def Setup.noEcho (P : Setup G v x l f c) :=
  ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out (fun _ => True) i b i (!b)

theorem Setup.tight_bad (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) : P.tight fs :=
  P.tight_of_four surface sq
    (fun _ => byContradiction fun n => bad (P.wins (P.exit_of_dead n))) no four

def Setup.alternates (P : Setup G v x l f c) (u : V) (i j : K G v x l c) : Prop :=
  ∀ s, (P.hitTwo (toggleAt i s) u ↔ ¬ P.hitTwo s u) ∧
    (P.hitTwo (toggleAt j s) u ↔ ¬ P.hitTwo s u) ∧
    (P.hitTwo (toggleAt j (toggleAt i s)) u ↔ P.hitTwo s u)

def Setup.linkedPair (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (i j : K G v x l c) : Prop :=
  i ∈ P.bc ∧ j ∈ P.bc ∧ j ≠ i ∧
  (∀ s, P.net fs s i + P.net fs s j = 5) ∧
  (∀ s, P.crossNet fs s i j = -25 ∧ P.squareLoop fs (fun _ => True) s i j) ∧
  ∃ u w, P.sensor fs i u ∧ P.sensor fs j w ∧
    P.alternates u i j ∧ P.alternates w j i ∧
    ∀ s, tag (cut G v).edge (lanePin x l) (P.half s) u =
      tag (cut G v).edge (lanePin x l) (P.half s) w

theorem Setup.link_pair (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs)
    (mi : i ∈ P.bc) (mj : j ∈ P.bc) (ne : j ≠ i)
    (sum : ∀ s, P.net fs s i + P.net fs s j = 5) : P.linkedPair fs i j := by
  obtain ⟨u,ri⟩ := P.find_sensor bad surface tight mi
  obtain ⟨w,rj⟩ := P.find_sensor bad surface tight mj
  have rev (s) : P.net fs s j + P.net fs s i = 5 := (Int.add_comm _ _).trans (sum s)
  exact ⟨mi,mj,ne,sum,P.pair_loop surface tight mi mj ne sum,u,w,ri,rj,
    P.hit_parity tight ri mi mj sum,P.hit_parity tight rj mj mi rev,P.pair_tag bad ri.1 rj.1 sum⟩

theorem Setup.persistent_partner (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) (mi : i ∈ P.bc) :
    ∃ j, P.linkedPair fs i j := by
  obtain ⟨g,rd⟩ := P.read_all bad surface tight
  obtain ⟨j,mj,ne,sum⟩ := P.paired_reader bad surface tight g rd mi (fun _ => false)
  exact ⟨j,P.link_pair bad surface tight mi mj ne sum⟩

/-- 固定配对跨过了所有初始 AD 冻结参数。两个负二环共用任意指定的起点。 -/
theorem Setup.persistent_pairs (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) :
    ∃ i j k m, P.bc.Perm [i,j,k,m] ∧ P.linkedPair fs i j ∧ P.linkedPair fs k m := by
  have tight := P.tight_bad bad surface sq no four
  obtain ⟨i,j,k,m,perm,ij,km,_⟩ := P.fixed_pairs bad surface tight four (fun _ => false)
  have nd := perm.nodup_iff.mp P.bc_nd
  have n : i ∉ [j,k,m] := (List.nodup_cons.mp nd).1
  have r : k ∉ [m] := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1
  refine ⟨i,j,k,m,perm,P.link_pair bad surface tight (perm.mem_iff.mpr (by simp))
    (perm.mem_iff.mpr (by simp)) (fun e => n (by simp [e])) ij,
    P.link_pair bad surface tight (perm.mem_iff.mpr (by simp))
      (perm.mem_iff.mpr (by simp)) (fun e => r (by simp [e])) km⟩

theorem Setup.one_exception (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) (mi : i ∈ P.bc)
    (exceptions : ∀ j ∈ P.bc, j ≠ i → ∃ s, P.crossNet fs s i j ≠ -25) : DoubleUse G v := by
  apply byContradiction
  intro bad
  obtain ⟨j,_,mj,ne,_,all,_⟩ := P.persistent_partner bad surface
    (P.tight_bad bad surface sq no four) mi
  obtain ⟨s,fail⟩ := exceptions j mj ne
  exact fail (all s).1

theorem Setup.patch_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) (mi : i ∈ P.bc)
    (blocked : ∀ j ∈ P.bc, j ≠ i → ∃ s : Bits G v x l c, ∃ outer : List (Ten.Edge V),
      P.Patch fs [i] [] outer ∧ Flux.Integrates (fun u z => (u,z) ∈ outer)
        (fun u z => P.weight s u z - P.weight (toggleAt j s) u z)) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  have t := P.tight_bad bad surface sq no four
  apply bad
  refine P.one_exception surface sq no four mi ?_
  intro j mj ne
  obtain ⟨s,_,patch,pot⟩ := blocked j mj ne
  refine ⟨s,?_⟩
  rw [P.no_patch_cross surface (t.1 s) (t.1 _) patch pot]
  decide


/-- 只用一个中间截面及起始空间对边的连通证书，不预设读数顶点的选择。 -/
def Setup.junction (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (s : Bits G v x l c) (i j : K G v x l c) : Prop :=
  ∃ u z w r, (u,z) ∈ fs.flatMap (P.collarAt i) ∧ (w,r) ∈ fs.flatMap (P.collarAt j) ∧
    Reach (cut G v).edge c u (x Seat.r) ∧ Reach (cut G v).edge c w (x Seat.r) ∧
    mask (P.half s) u = (f B).1 ∧ Free (cut G v).edge (lanePin x l) (P.half s) u ∧
    Reach (cut G v).edge (P.half s) u w

theorem Setup.pair_junction (P : Setup G v x l f c)
    (link : P.linkedPair fs i j) (s : Bits G v x l c) : P.junction fs s i j := by
  obtain ⟨_,_,_,_,_,u,w,ri,rj,_,_,tags⟩ := link
  obtain ⟨z,uz⟩ := ri.2.2.1
  obtain ⟨r,wr⟩ := rj.2.2.1
  obtain ⟨k,h⟩ := ri.1.2.1 s
  have ub : mask (P.half s) u = (f B).1 :=
    (ri.1.1 s).elim (congrArg Prod.fst) (fun e => (congrArg Prod.fst e).trans P.pair.symm)
  have wa := (tag_mem_iff k w).mp ((tags s).symm.trans h)
  have ua := (tag_mem_iff k u).mp h
  obtain ⟨o,free,eq⟩ := k.property
  rw [eq] at wa ua
  exact ⟨u,z,w,r,uz,wr,ri.2.1,rj.2.1,ub,
    fun y p => free y (ua.append p), (Reduction.reverse_walk ua).append wa⟩

theorem Setup.junction_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) (mi : i ∈ P.bc)
    (separate : ∀ j ∈ P.bc, j ≠ i → ∃ s, ¬ P.junction fs s i j) : DoubleUse G v := by
  apply byContradiction
  intro bad
  obtain ⟨j,link⟩ := P.persistent_partner bad surface (P.tight_bad bad surface sq no four) mi
  obtain ⟨s,fail⟩ := separate j link.2.1 link.2.2.1
  exact fail (P.pair_junction link s)


/-- 只比较第二时刻的 A 顶点。单点更新源在 BC，故这一时刻的 C 集合不动。 -/
def Setup.grows (P : Setup G v x l f c) (s : Bits G v x l c) (i : K G v x l c) :=
  ∀ z, P.history s z 2 = A → P.history (toggleAt i s) z 2 = A

theorem Setup.no_growth_pair (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (link : P.linkedPair fs i j) (s : Bits G v x l c) :
    ¬ (P.grows s i ∧ P.grows (toggleAt j s) i) := by
  obtain ⟨mi,_,_,_,_,u,_,_,_,flip,_⟩ := link
  have miss (t) (g : P.grows t i) : ¬ P.hitTwo t u := by
    intro hit
    have changed : t i ≠ toggleAt i t i := by simp [toggleAt,ReturnOrder.set_at]
    have h := P.hit_mono (all t) (all (toggleAt i t)) mi
      (fun _ ne => (ReturnOrder.set_off _ _ ne).symm) changed g hit
    exact (flip t).1.mp h hit
  exact fun m => miss _ m.2 ((flip s).2.1.mpr (miss _ m.1))

theorem Setup.early_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) (mi : i ∈ P.bc)
    (test : ∀ j ∈ P.bc, j ≠ i → ∃ s, P.grows s i ∧ P.grows (toggleAt j s) i) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  have tight := P.tight_bad bad surface sq no four
  obtain ⟨j,link⟩ := P.persistent_partner bad surface tight mi
  obtain ⟨s,m⟩ := test j link.2.1 link.2.2.1
  exact P.no_growth_pair tight.1 link s m

/-- 只需一条边有相同的 A 集合。 -/
theorem Setup.same_two_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) (mi : i ∈ P.bc)
    (s : Bits G v x l c)
    (same : ∀ z, P.history s z 2 = A ↔ P.history (toggleAt i s) z 2 = A) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  have tight := P.tight_bad bad surface sq no four
  obtain ⟨j,_,_,_,_,_,u,_,_,_,flip,_⟩ := P.persistent_partner bad surface tight mi
  have changed : s i ≠ toggleAt i s i := by simp [toggleAt,ReturnOrder.set_at]
  have off : ∀ k, k ≠ i → s k = toggleAt i s k :=
    fun _ n => (ReturnOrder.set_off _ _ n).symm
  have yes := P.hit_mono (tight.1 s) (tight.1 _) mi off changed (fun z => (same z).mp) (u := u)
  have back := P.hit_mono (tight.1 _) (tight.1 s) mi (fun k n => (off k n).symm)
    (Ne.symm changed) (fun z => (same z).mpr) (u := u)
  have n : ¬ P.hitTwo s u := fun hit => (flip s).1.mp (yes hit) hit
  exact n (back ((flip s).1.mpr n))

end Xinghan.Joint
