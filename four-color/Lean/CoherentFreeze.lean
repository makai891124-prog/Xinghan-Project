import ReturnNet
import ReturnField
import ReturnPull
import ThinSpectrum

/-!
# 先联立单比特扰动的两端，再投影到冻结参数

从两个完整的十步见证中取一对，要求源位相反、其余位逐位共用。
在一个合取项内消去活动位，留下哪些冻结参数容许这条有向带符号影响边。
若某个冻结参数避开一切与层号和定向不合的边，便有一份实际出口。

只在两个起点均受阻时记录这条边。若切片内有人提前走出，则已经成功。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.ReturnOrder (Frozen Ranked Influence)
open Xinghan.Clauses (Event Fires Avoids)
open Xinghan.Sieve (hit)

variable {I : Type}

/-- 投影到 L 以外的坐标。先检验被消去的每一位是否有允许值。 -/
def canHide (L : List I) (E : Event I) := ∀ i ∈ L, ∃ a, E i a

def overlook (L : List I) (E : Event I) : Event I := fun i b => i ∉ L → E i b

noncomputable def projectFrozen (L : List I) (T : List (Event I)) : List (Event I) :=
  (Sieve.restrictTo T (canHide L)).map (overlook L)

theorem hide_iff (L : List I) (E : Event I) (a : I → Bool) :
    canHide L E ∧ Fires (overlook L E) a ↔ ∃ σ, Frozen L a σ ∧ Fires E σ := by
  constructor
  · rintro ⟨h,vis⟩
    let σ := fun i => if m : i ∈ L then choose (h i m) else a i
    refine ⟨σ,fun _ o => dite_eq_right o,fun i => ?_⟩
    by_cases m : i ∈ L
    · simp only [σ,dite_eq_left m]
      exact choose_spec (h i m)
    · simp only [σ,dite_eq_right m]
      exact vis i m
  · rintro ⟨σ,fr,g⟩
    exact ⟨fun i _ => ⟨_,g i⟩,fun i off => (fr i off) ▸ g i⟩

theorem projectFrozen_iff (L : List I) (T : List (Event I)) (a : I → Bool) :
    hit (projectFrozen L T) Fires a ↔ ∃ σ, Frozen L a σ ∧ hit T Fires σ := by
  constructor
  · rintro ⟨_,m,r⟩
    obtain ⟨E,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨mem,ok⟩ := Clauses.mem_restrict.mp k
    obtain ⟨σ,fr,h⟩ := (hide_iff L E a).mp ⟨ok,r⟩
    exact ⟨σ,fr,E,mem,h⟩
  · rintro ⟨σ,fr,E,m,h⟩
    obtain ⟨ok,r⟩ := (hide_iff L E a).mpr ⟨σ,fr,h⟩
    exact ⟨_,List.mem_map.mpr ⟨E,Clauses.mem_restrict.mpr ⟨m,ok⟩,rfl⟩,r⟩

/-- A 读初态，D 读仅把 i 改成 !b 的另一份初态。
    两端对于每个其余坐标必须接受同一个取值。 -/
noncomputable def couple (i : I) (b : Bool) (A D : Event I) : Event I :=
  fun j x => (j = i → x = b) ∧ A j x ∧ D j (if j = i then !b else x)

theorem couple_iff (i : I) (b : Bool) (A D : Event I) (σ : I → Bool) :
    Fires (couple i b A D) σ ↔
      σ i = b ∧ Fires A σ ∧ Fires D (ReturnOrder.set i (!b) σ) := by
  constructor
  · exact fun h => ⟨(h i).1 rfl,fun j => (h j).2.1,fun j => (h j).2.2⟩
  · rintro ⟨e,u,v⟩ j
    exact ⟨fun g => (congrArg σ g).trans e,u j,v j⟩

noncomputable def paired (i : I) (b : Bool) (T U : List (Event I)) :=
  T.flatMap fun A => U.map (couple i b A)

theorem paired_iff (i : I) (b : Bool) (T U : List (Event I)) (σ : I → Bool) :
    hit (paired i b T U) Fires σ ↔
      σ i = b ∧ hit T Fires σ ∧ hit U Fires (ReturnOrder.set i (!b) σ) := by
  constructor
  · rintro ⟨_,m,h⟩
    obtain ⟨A,a,k⟩ := List.mem_flatMap.mp m
    obtain ⟨D,d,rfl⟩ := List.mem_map.mp k
    obtain ⟨e,u,v⟩ := (couple_iff i b A D σ).mp h
    exact ⟨e,⟨A,a,u⟩,D,d,v⟩
  · rintro ⟨e,⟨A,a,u⟩,D,d,v⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨A,a,List.mem_map.mpr ⟨D,d,rfl⟩⟩,
      (couple_iff i b A D σ).mpr ⟨e,u,v⟩⟩

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a : Bits G v x l c}
  {L : List (K G v x l c)} {i j : K G v x l c} {b d : Bool}

noncomputable def Setup.endReading (P : Setup G v x l f c) (j : K G v x l c) (d : Bool) :=
  BitFiber.compile (cut G v).edge (Fixed.lanePin x l) c (P.lap (P.lap [markBit j d]))

theorem Setup.endReading_iff (P : Setup G v x l f c) (j : K G v x l c) (d : Bool)
    (σ : Bits G v x l c) :
    hit (P.endReading j d) Fires σ ↔ P.live σ ∧ P.out σ j = d := by
  rw [Setup.endReading,BitFiber.hits_iff,P.lap_iff,P.lap_iff,mark_iff,← and_assoc]
  rfl

noncomputable def Setup.edgeEvents (P : Setup G v x l f c) (L : List (K G v x l c))
    (i : K G v x l c) (b : Bool) (j : K G v x l c) (d : Bool) :=
  projectFrozen L (paired i b (P.endReading j d) (P.endReading j (!d)))

theorem alt_value {a b : Bool} (ne : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem Setup.edgeEvents_iff (P : Setup G v x l f c) (sub : L ⊆ P.bc)
    (mi : i ∈ L) (mj : j ∈ L) :
    hit (P.edgeEvents L i b j d) Fires a ↔ P.Wire L a i b j d := by
  simp only [Setup.edgeEvents,projectFrozen_iff,paired_iff,P.endReading_iff]
  constructor
  · rintro ⟨σ,fr,e,⟨live,xj⟩,lt,yj⟩
    let τ := ReturnOrder.set i (!b) σ
    have off (k) (ne : k ≠ i) : σ k = τ k := (ReturnOrder.set_off _ _ ne).symm
    have ft : Frozen L a τ := fun k out =>
      (off k (fun eq => out (eq.symm ▸ mi))).symm.trans (fr k out)
    have flip : σ i ≠ τ i := by simp [τ,e,ReturnOrder.set_at]
    have out : P.out σ j ≠ P.out τ j := by
      change P.out τ j = !d at yj
      simp [xj,yj]
    have src := P.single_source off flip
    refine ⟨mi,mj,sub mi,sub mj,σ,τ,fr,ft,live,lt,off,e,flip,xj,out,src,?_⟩
    intro u mem
    have diff : P.last σ u ≠ P.last τ u := by
      rw [← P.out_exact live,← P.out_exact lt]
      exact fun eq => out ((P.bit_eq (BitFiber.tag_of_mem j mem)).mp eq)
    obtain ⟨z,h,relay⟩ := ReturnFront.ten_source diff
    exact ⟨diff,z,(src z).mp h,relay⟩
  · rintro ⟨_,_,_,_,σ,τ,fr,_,live,lt,off,e,flip,xj,out,_⟩
    have eq : ReturnOrder.set i (!b) σ = τ := by
      funext k
      by_cases h : k = i
      · subst k
        rw [ReturnOrder.set_at,← e,alt_value flip]
      · rw [ReturnOrder.set_off _ _ h,off k h]
    refine ⟨σ,fr,e,⟨live,xj⟩,?_⟩
    rw [eq]
    exact ⟨lt,(alt_value out).trans (congrArg Bool.not xj)⟩


def Incompatible (rank : I → Nat) (phase : I → Bool) (i : I) (b : Bool) (j : I) (d : Bool) :=
  ¬ (rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j)))

noncomputable def Setup.badEvents (P : Setup G v x l f c) (L : List (K G v x l c))
    (rank : K G v x l c → Nat) (phase : Bits G v x l c) :=
  L.flatMap fun i => [false,true].flatMap fun b =>
    L.flatMap fun j => [false,true].flatMap fun d =>
      if Incompatible rank phase i b j d then P.edgeEvents L i b j d else []

theorem hit_flat {J : Type} (M : List J) (T : J → List (Event I)) (a : I → Bool) :
    hit (M.flatMap T) Fires a ↔ ∃ j ∈ M, hit (T j) Fires a := by
  constructor
  · rintro ⟨E,m,h⟩
    obtain ⟨j,m,g⟩ := List.mem_flatMap.mp m
    exact ⟨j,m,E,g,h⟩
  · rintro ⟨j,m,E,g,h⟩
    exact ⟨E,List.mem_flatMap.mpr ⟨j,m,g⟩,h⟩

theorem hit_guard (p : Prop) (T : List (Event I)) (a : I → Bool) :
    hit (if p then T else []) Fires a ↔ p ∧ hit T Fires a := by
  by_cases h : p <;> simp [h,hit]

theorem bool_mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp

variable {rank : K G v x l c → Nat} {phase : Bits G v x l c}

theorem Setup.badEvents_iff (P : Setup G v x l f c) (sub : L ⊆ P.bc) :
    hit (P.badEvents L rank phase) Fires a ↔
      ∃ i b j d, P.Wire L a i b j d ∧ Incompatible rank phase i b j d := by
  simp only [Setup.badEvents,hit_flat,hit_guard]
  constructor
  · rintro ⟨i,mi,b,_,j,mj,d,_,bad,h⟩
    exact ⟨i,b,j,d,(P.edgeEvents_iff sub mi mj).mp h,bad⟩
  · rintro ⟨i,b,j,d,h,bad⟩
    exact ⟨i,h.1,b,bool_mem _,j,h.2.1,d,bool_mem _,bad,(P.edgeEvents_iff sub h.1 h.2.1).mpr h⟩

theorem Setup.ranked_slice (P : Setup G v x l f c) (sub : L ⊆ P.bc)
    (live : ∀ σ, Frozen L a σ → P.live σ) :
    Avoids (P.badEvents L rank phase) a ↔ Ranked L P.out a rank phase := by
  rw [Clauses.avoids_iff,P.badEvents_iff sub]
  constructor
  · intro clear i b j d edge
    exact byContradiction (fun bad => clear ⟨i,b,j,d,(P.wire_iff sub live).mpr edge,bad⟩)
  · rintro ok ⟨i,b,j,d,wire,bad⟩
    exact bad (ok _ _ _ _ ((P.wire_iff sub live).mp wire))

/-- 即使活动位表包括部分可剥离位，只要包含整个 core 就足够。 -/
theorem Setup.freeze_exit (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (sub : P.core ⊆ L) (bc : L ⊆ P.bc)
    (avoid : Avoids (P.badEvents L rank phase) a) :
    ∃ σ, Frozen L a σ ∧ P.exitAt σ := by
  by_cases live : ∀ σ, Frozen L a σ → P.live σ
  · obtain ⟨σ,fr,ok⟩ := ((P.ranked_slice bc live).mp avoid).fixed
    obtain ⟨j,m,ne⟩ := P.core_flip disk (live σ fr)
    exact (ne (ok j (sub m))).elim
  · obtain ⟨σ,fail⟩ := not_forall.mp live
    obtain ⟨fr,stop⟩ := Classical.not_imp.mp fail
    exact ⟨σ,fr,P.exit_of_dead stop⟩


theorem Setup.freeze_agree (P : Setup G v x l f c) (bc : L ⊆ P.bc)
    (avoid : Avoids (P.badEvents L rank phase) a) :
    ∃ σ, Frozen L a σ ∧ (P.exitAt σ ∨ (P.live σ ∧ ∀ i ∈ L, P.out σ i = σ i)) := by
  by_cases live : ∀ σ, Frozen L a σ → P.live σ
  · obtain ⟨σ,fr,ok⟩ := ((P.ranked_slice bc live).mp avoid).fixed
    exact ⟨σ,fr,.inr ⟨live σ fr,ok⟩⟩
  · obtain ⟨σ,fail⟩ := not_forall.mp live
    obtain ⟨fr,stop⟩ := Classical.not_imp.mp fail
    exact ⟨σ,fr,.inl (P.exit_of_dead stop)⟩

/-- 活动位不参与参数计数。选定一个延拓只是为了给原事件表供值。 -/
abbrev Outside (T : List I) := {i : I // i ∉ T}

noncomputable def extend (T : List I) (g : Outside T → Bool) : I → Bool :=
  fun i => if h : i ∉ T then g ⟨i,h⟩ else false

theorem outside_exists (P : Setup G v x l f c) (L : List (K G v x l c)) :
    ∃ ys : List (Outside L), ys.Nodup ∧ ∀ i, i ∈ ys := by
  let send : K G v x l c → Option (Outside L) :=
    fun j => if h : j ∉ L then some ⟨j,h⟩ else none
  obtain ⟨ys,nd,sub⟩ := OrbitCount.unique_cover (P.keys.filterMap send)
  refine ⟨ys,nd,fun i => sub (List.mem_filterMap.mpr ⟨i.val,P.key_mem _,?_⟩)⟩
  exact dite_eq_left i.property

noncomputable def Setup.params (P : Setup G v x l f c) (L : List (K G v x l c)) :=
  choose (outside_exists P L)

theorem Setup.params_nd (P : Setup G v x l f c) (L : List (K G v x l c)) :
    (P.params L).Nodup := (choose_spec (outside_exists P L)).1

theorem Setup.params_all (P : Setup G v x l f c) (L : List (K G v x l c)) :
    ∀ i, i ∈ P.params L := (choose_spec (outside_exists P L)).2

noncomputable def compress (T : List I) (U : List (Event I)) :=
  (Sieve.restrictTo U (fun E => ∀ i ∈ T, E i false)).map
    (fun E (j : Outside T) => E j.val)

theorem compress_iff (T : List I) (U : List (Event I)) (g : Outside T → Bool) :
    hit (compress T U) Fires g ↔ hit U Fires (extend T g) := by
  constructor
  · rintro ⟨_,m,h⟩
    obtain ⟨E,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,stat⟩ := Clauses.mem_restrict.mp k
    refine ⟨E,u,fun i => ?_⟩
    by_cases z : i ∉ T
    · rw [extend,dite_eq_left z]
      exact h ⟨i,z⟩
    · rw [extend,dite_eq_right z]
      exact stat i (not_not.mp z)
  · rintro ⟨E,m,h⟩
    have ok (i) (z : i ∈ T) : E i false := by simpa [extend,z] using h i
    refine ⟨_,List.mem_map.mpr ⟨E,Clauses.mem_restrict.mpr ⟨m,ok⟩,rfl⟩,fun i => ?_⟩
    simpa [extend,i.property] using h i.val

abbrev Gauge (I : Type) := (I → Nat) × (I → Bool)

def together (T U : List (Event I)) : List (Event I) :=
  T.flatMap fun A => U.map (SignCube.cap A)

theorem together_iff (T U : List (Event I)) (g : I → Bool) :
    hit (together T U) Fires g ↔ hit T Fires g ∧ hit U Fires g := by
  rw [together,hit_flat]
  constructor
  · rintro ⟨A,m,_,k,g⟩
    obtain ⟨D,n,rfl⟩ := List.mem_map.mp k
    obtain ⟨x,y⟩ := (SignCube.fires_cap _ _ _).mp g
    exact ⟨⟨_,m,x⟩,_,n,y⟩
  · rintro ⟨⟨A,m,x⟩,D,n,y⟩
    exact ⟨A,m,_,List.mem_map.mpr ⟨D,n,rfl⟩,(SignCube.fires_cap _ _ _).mpr ⟨x,y⟩⟩

/-- 只有清单中每套标定都出现不相容影响边时，才记为该参数受阻。 -/
noncomputable def Setup.obstacles (P : Setup G v x l f c) (L : List (K G v x l c)) :
    List (Gauge (K G v x l c)) → List (Event (Outside L))
  | [] => [fun _ _ => True]
  | z :: zs => together (compress L (P.badEvents L z.1 z.2)) (P.obstacles L zs)

theorem Setup.obstacles_iff (P : Setup G v x l f c) (L : List (K G v x l c))
    (zs : List (Gauge (K G v x l c))) (g : Outside L → Bool) :
    Avoids (P.obstacles L zs) g ↔
      ∃ z ∈ zs, Avoids (P.badEvents L z.1 z.2) (extend L g) := by
  induction zs with
  | nil => simp [Setup.obstacles,Avoids,Fires]
  | cons z zs ih =>
    rw [Setup.obstacles,Clauses.avoids_iff,together_iff,compress_iff]
    rw [show (∃ w ∈ z :: zs, Avoids (P.badEvents L w.1 w.2) (extend L g)) ↔
        Avoids (P.badEvents L z.1 z.2) (extend L g) ∨
        ∃ w ∈ zs, Avoids (P.badEvents L w.1 w.2) (extend L g) by simp]
    rw [← ih,Clauses.avoids_iff,Clauses.avoids_iff]
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun nn b => h ⟨not_not.mp nn,b⟩),
      fun h a => h.elim (fun u => u a.1) (fun v => v a.2)⟩


variable {zs : List (Gauge (K G v x l c))} {t : Outside L → Bool}

/-- 避开受阻表的正是至少有一套候选标定可用的冻结参数。
    每个参数只计一次，即使能通过多套标定。 -/
theorem Setup.frozen_count (P : Setup G v x l f c) (L : List (K G v x l c))
    (zs : List (Gauge (K G v x l c))) :
    SignCube.response (P.params L) (fun _ => false) (P.obstacles L zs) =
      (Sieve.count (Fixed.switchCube (P.params L))
        (fun g => ∃ z ∈ zs, Avoids (P.badEvents L z.1 z.2) (extend L g)) : Int) := by
  rw [SignCube.response_count (P.params_nd L) (P.params_all L)]
  exact congrArg Int.ofNat (Sieve.count_congr fun g _ => P.obstacles_iff L zs g)

theorem Setup.frozen_agree (P : Setup G v x l f c) (bc : L ⊆ P.bc)
    (sig : SignCube.response (P.params L) t (P.obstacles L zs) ≠ 0) :
    ∃ g : Outside L → Bool, ∃ σ, Frozen L (extend L g) σ ∧
      (P.exitAt σ ∨ (P.live σ ∧ ∀ i ∈ L, P.out σ i = σ i)) := by
  obtain ⟨g,h⟩ := SignCube.response_exit (P.params_nd L) (P.params_all L) sig
  obtain ⟨_,_,ok⟩ := (P.obstacles_iff L zs g).mp h
  exact ⟨g,P.freeze_agree bc ok⟩

theorem Setup.frozen_exit (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (sub : P.core ⊆ L) (bc : L ⊆ P.bc)
    (sig : SignCube.response (P.params L) t (P.obstacles L zs) ≠ 0) :
    ∃ g : Outside L → Bool, ∃ σ, Frozen L (extend L g) σ ∧ P.exitAt σ := by
  obtain ⟨g,h⟩ := SignCube.response_exit (P.params_nd L) (P.params_all L) sig
  obtain ⟨_,_,ok⟩ := (P.obstacles_iff L zs g).mp h
  exact ⟨g,P.freeze_exit disk sub bc ok⟩

/-- 没有出口时，受阻表含不可删减全覆盖。每项都有一个私有冻结参数。
    在同一参数下每套标定都必须出现一条实际不相容的边。 -/
theorem Setup.frozen_core (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (sub : P.core ⊆ L) (bc : L ⊆ P.bc) (zs : List (Gauge (K G v x l c)))
    (bad : ∀ σ, ¬ P.exitAt σ) :
    ∃ M, M.Sublist (P.obstacles L zs) ∧ M.Nodup ∧ ¬ Clauses.Exit M ∧
      Sieve.count (P.params L) (fun i => Clauses.Used i M) < M.length ∧
      ∀ E ∈ M, ∃ g, Clauses.Private M E g ∧
        ∀ z ∈ zs, ∃ i b j d, P.Wire L (extend L g) i b j d ∧ Incompatible z.1 z.2 i b j d := by
  have no : ¬ Clauses.Exit (P.obstacles L zs) := by
    rintro ⟨g,h⟩
    obtain ⟨_,_,ok⟩ := (P.obstacles_iff L zs g).mp h
    obtain ⟨σ,_,exit⟩ := P.freeze_exit disk sub bc ok
    exact bad σ exit
  obtain ⟨M,part,nd,full,ir,lt⟩ := Clauses.tarsi_core (P.params_nd L) no
  refine ⟨M,part,nd,full,lt,fun E m => ?_⟩
  obtain ⟨g,h⟩ := ir E m
  refine ⟨g,h,fun z rz => (P.badEvents_iff bc).mp ?_⟩
  apply byContradiction
  intro empty
  exact no ⟨g,(P.obstacles_iff L zs g).mpr ⟨z,rz,(Clauses.avoids_iff _ _).mpr empty⟩⟩

end Xinghan.Joint
