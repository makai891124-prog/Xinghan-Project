import ReturnPull
import ReturnIndex
import ReturnNet
import ReturnSeam
import ReturnBoxes

/-!
# 一张原图上的最小分量集、容斥与时空影响

先删去 AD 对边可逐叶消去的 BC 分量，再选一个按包含极小的分量集。
若有走满两轮的轨迹，必有一个只用这组位的严格负系数。
若某个冻结切片没有出口，在同一组位上还必须能找到带真实传播见证的负闭路。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.ReturnOrder (Frozen)
open Xinghan.ReturnWalsh (corr)
open Xinghan.SignCube (total response character)
open Xinghan.Sieve (count)

variable {L : List (K G v x l c)} {a : Bits G v x l c}

def Setup.covers (P : Setup G v x l f c) (L : List (K G v x l c)) :=
  ∀ σ, P.live σ → ∃ i ∈ L, P.out σ i ≠ σ i

def Setup.indispensable (P : Setup G v x l f c) (L : List (K G v x l c)) :=
  ∀ i ∈ L, ∃ σ, P.live σ ∧ P.out σ i ≠ σ i ∧ ∀ j ∈ L, j ≠ i → P.out σ j = σ j

theorem Setup.shrink (P : Setup G v x l f c) (L : List (K G v x l c))
    (hit : P.covers L) :
    ∃ M, M.Sublist L ∧ P.covers M ∧ P.indispensable M := by
  by_cases stop : P.indispensable L
  · exact ⟨L,List.Sublist.refl _,hit,stop⟩
  obtain ⟨i,miss⟩ := not_forall.mp stop
  obtain ⟨m,none⟩ := Classical.not_imp.mp miss
  let R := L.filter (fun j => decide (j ≠ i))
  have sub : R.Sublist L := List.filter_sublist
  have mem (j) : j ∈ R ↔ j ∈ L ∧ j ≠ i := by simp [R]
  have short : R.length < L.length := by
    apply Nat.lt_of_not_le
    intro le
    have eq := sub.eq_of_length_le le
    exact ((mem i).mp (eq.symm ▸ m)).2 rfl
  have keep : P.covers R := by
    intro s h
    apply byContradiction
    intro no
    have fix (j) (mj : j ∈ L) (ne : j ≠ i) : P.out s j = s j :=
      byContradiction fun d => no ⟨j,(mem j).mpr ⟨mj,ne⟩,d⟩
    obtain ⟨j,mj,d⟩ := hit s h
    by_cases e : j = i
    · subst j
      exact none ⟨s,h,d,fix⟩
    exact d (fix _ mj e)
  obtain ⟨M,u,h,k⟩ := P.shrink R keep
  exact ⟨M,u.trans sub,h,k⟩
termination_by L.length
decreasing_by exact short

theorem Setup.core_sub (P : Setup G v x l f c) : P.core.Sublist P.bc :=
  List.filter_sublist

theorem Setup.core_covers (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x) :
    P.covers P.core := fun _ => P.core_flip disk

noncomputable def Setup.coeff (P : Setup G v x l f c) (L : List (K G v x l c))
    (t : Bits G v x l c) :=
  response P.keys t (P.signEventsOn L t (-1)) - response P.keys t (P.signEventsOn L t 1)

theorem Setup.vanish (P : Setup G v x l f c) (sub : L.Sublist P.keys) (hit : P.covers L) :
    total L (P.coeff L) = 0 := by
  unfold Setup.coeff
  rw [P.pull_diagonal sub,Sieve.count_none]
  · simp
  · rintro s _ ⟨hs,all⟩
    obtain ⟨i,mi,ne⟩ := hit s hs
    exact ne (all i mi).symm

theorem Setup.neg_majority (P : Setup G v x l f c) (sub : L.Sublist P.keys)
    (hit : P.covers L) (someLive : ∃ σ, P.live σ) :
    ∃ t ∈ switchCube L, (∃ i ∈ L, t i = true) ∧ P.coeff L t < 0 ∧
      count (switchCube P.keys) P.live <
        2 * count (switchCube P.keys) (fun σ => P.live σ ∧
          character L t σ ≠ character L t (P.out σ)) := by
  have first : ∃ σ ∈ switchCube P.keys, P.live σ := by
    obtain ⟨s,h⟩ := someLive
    exact ⟨s,Fixed.cube_total P.key_mem s,h⟩
  obtain ⟨t,m,n,k⟩ := ReturnWalsh.negative (a := id) (b := P.out)
    (P.key_nd.sublist sub) first (by
      intro s _ hs agree
      obtain ⟨i,mi,ne⟩ := hit s hs
      exact ne (agree i mi).symm)
  exact ⟨t,m,n,by unfold Setup.coeff; rwa [← P.pull_corr_sub sub m],(ReturnWalsh.negative_iff _ _ _ _ _ _).mp k⟩


theorem Setup.route_or_success (P : Setup G v x l f c)
    (sub : L ⊆ P.bc) (hit : P.covers L) (a : Bits G v x l c) :
    (∃ i ∈ L, ∃ b, P.Route L a i b i (!b)) ∨ ∃ σ, Frozen L a σ ∧ P.exitAt σ := by
  by_cases all : ∀ σ, Frozen L a σ → P.live σ
  · refine Or.inl (P.negative_route sub all ?_)
    intro σ fr fixed
    obtain ⟨i,m,d⟩ := hit σ (all σ fr)
    exact d (fixed i m)
  obtain ⟨σ,k⟩ := not_forall.mp all
  obtain ⟨fr,no⟩ := Classical.not_imp.mp k
  exact Or.inr ⟨σ,fr,P.exit_of_dead no⟩

theorem Setup.core_wins (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (rank : K G v x l c → Nat) (phase : K G v x l c → Bool)
    (check : ∀ i b j d, P.Wire P.core a i b j d →
      rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j))) :
    ∃ σ, Frozen P.core a σ ∧ P.exitAt σ ∧ DoubleUse G v := by
  have success : ∃ σ, Frozen P.core a σ ∧ P.exitAt σ := by
    apply byContradiction
    intro no
    have all : ∀ σ, Frozen P.core a σ → P.live σ :=
      fun s fr => byContradiction fun dead => no ⟨s,fr,P.exit_of_dead dead⟩
    have good : ReturnOrder.Ranked P.core P.out a rank phase :=
      fun i b j d e => check i b j d ((P.wire_iff P.core_sub.subset all).mpr e)
    obtain ⟨s,fr,fix⟩ := good.fixed
    obtain ⟨i,m,ne⟩ := P.core_flip disk (all s fr)
    exact ne (fix i m)
  obtain ⟨s,fr,win⟩ := success
  exact ⟨s,fr,win,P.wins win⟩

/-- 所有保留的分量在同一份实现上都被检验。
    极小分量集、正负号差和传播闭路共享同一个坐标子表。 -/
theorem Setup.joint_test (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (someLive : ∃ σ, P.live σ) :
    ∃ L, L.Sublist P.core ∧ L.Nodup ∧ P.covers L ∧ P.indispensable L ∧
      total L (P.coeff L) = 0 ∧
      (∃ t ∈ switchCube L, (∃ i ∈ L, t i = true) ∧ P.coeff L t < 0 ∧
        count (switchCube P.keys) P.live <
          2 * count (switchCube P.keys) (fun σ => P.live σ ∧
            character L t σ ≠ character L t (P.out σ))) ∧
      ∀ a, (∃ i ∈ L, ∃ b, P.Route L a i b i (!b)) ∨
        ∃ σ, Frozen L a σ ∧ P.exitAt σ := by
  obtain ⟨M,sub,hit,each⟩ := P.shrink P.core (P.core_covers disk)
  have s := sub.trans P.core_sub
  have m : M.Sublist P.keys := s.trans List.filter_sublist
  exact ⟨M,sub,P.key_nd.sublist m,hit,each,P.vanish m hit,P.neg_majority m hit someLive,
    P.route_or_success s.subset hit⟩

/-- 对角项不靠空方向独自撑起。负相关若被排除，则当前块所有起点都能退出。 -/
theorem Setup.exit_of_nonneg (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (nn : ∀ t ∈ switchCube P.core, (∃ i ∈ P.core, t i = true) → 0 ≤ P.coeff P.core t)
    (σ : Bits G v x l c) : P.exitAt σ := by
  apply P.exit_of_dead
  intro h
  have sub : P.core.Sublist P.keys := P.core_sub.trans List.filter_sublist
  obtain ⟨t,m,n,neg,_⟩ := P.neg_majority sub (P.core_covers disk) ⟨σ,h⟩
  exact Int.not_lt.mpr (nn t m n) neg



/-- 独立于圆盘的保向充分条件。在实际走完的两轮上检查影响边。
    若已存在提前出口，不把任意补齐的末态当作一次真实回返。 -/
theorem Setup.agree_or_exit (P : Setup G v x l f c) (sub : L ⊆ P.bc)
    (rank : K G v x l c → Nat) (phase : K G v x l c → Bool)
    (check : ∀ i b j d, P.Wire L a i b j d →
      rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j))) :
    ∃ σ, Frozen L a σ ∧
      (P.exitAt σ ∨ (P.live σ ∧ ∀ i ∈ L, P.out σ i = σ i)) := by
  by_cases all : ∀ σ, Frozen L a σ → P.live σ
  · have good : ReturnOrder.Ranked L P.out a rank phase :=
      fun i b j d e => check i b j d ((P.wire_iff sub all).mpr e)
    obtain ⟨s,fr,fix⟩ := good.fixed
    exact ⟨s,fr,.inr ⟨all s fr,fix⟩⟩
  obtain ⟨σ,k⟩ := not_forall.mp all
  obtain ⟨fr,no⟩ := Classical.not_imp.mp k
  exact ⟨σ,fr,.inl (P.exit_of_dead no)⟩

/-- 若连提前的出口也没有，三个观察须在同一张底图与同一个极小集上成立。 -/
theorem Setup.full_obstruction (P : Setup G v x l f c)
    {fs : List (Ten.Face V)} (surface : Flux.Surface (cut G v).edge x fs)
    (bad : ¬ DoubleUse G v) :
    (∀ σ, P.live σ ∧
      (∀ φ, (fs.map (P.signed_face σ φ)).sum = -10) ∧
      ∃ i ∈ P.bc, P.out σ i ≠ σ i ∧ ∀ φ, 0 < (fs.map (P.portion σ i φ)).sum) ∧
    ∃ L, L.Sublist P.core ∧ L.Nodup ∧ P.covers L ∧ P.indispensable L ∧
      total L (P.coeff L) = 0 ∧
      (∃ t ∈ switchCube L, (∃ i ∈ L, t i = true) ∧ P.coeff L t < 0 ∧
        count (switchCube P.keys) P.live <
          2 * count (switchCube P.keys) (fun σ => P.live σ ∧
            character L t σ ≠ character L t (P.out σ))) ∧
      ∀ a, ∃ i ∈ L, ∃ b, P.Route L a i b i (!b) := by
  have all (s) : P.live s := byContradiction fun dead => bad (P.wins (P.exit_of_dead dead))
  have disk := Flux.surface_iff.mpr ⟨fs,surface⟩
  obtain ⟨M,sub,nd,hit,every,zero,coeffs,paths⟩ :=
    P.joint_test disk ⟨_,all (fun _ => false)⟩
  refine ⟨fun s => ⟨all s,P.signed_ten (all s) surface,P.positive_key (all s) surface⟩,
    M,sub,nd,hit,every,zero,coeffs,?_⟩
  intro param
  exact (paths param).resolve_right (by
    rintro ⟨s,_,win⟩
    exact bad (P.wins win))

/-- 纯二位对照，未声称可以在五轮上实现。 -/
def quarter (z : Bool × Bool) := (z.2,!z.1)

theorem quarter_test :
    (∀ z, quarter (quarter (quarter (quarter z))) = z) ∧
    (∃ z, (quarter z).1 = z.1) ∧ (∃ z, (quarter z).2 = z.2) ∧
    (∀ z, quarter z ≠ z) ∧
    (∀ z, ((quarter z).1 ^^ (quarter z).2) = !(z.1 ^^ z.2)) := by
  refine ⟨?_,⟨(false,false),rfl⟩,⟨(false,true),rfl⟩,?_,?_⟩
  · rintro ⟨i,j⟩
    simp [quarter]
  · rintro ⟨i,j⟩ eq
    have f := congrArg Prod.fst eq
    have g := congrArg Prod.snd eq
    change j = i at f
    change (!i) = j at g
    exact (Bool.not_eq_self i).mp (g.trans f)
  · rintro ⟨i,j⟩
    simp [quarter,Bool.xor_comm]


end Xinghan.Joint
