import JamWitness
import CrossMask

/-!
# 等重实例上，联合出口的带符号容斥恒为零

两份实现分别在第一位投影的两个单点组中，在第二位投影同属一个有真实
跨越的两点组，异或投影又将它们分开。三个方向都用原图的见证编译事件。
-/

namespace Xinghan.JamWitness

open Xinghan.Boundary (Color)
open Xinghan.BitFiber
open Xinghan.BitFiber.Reading
open V
open Classical

def states : List (V → Color) := [d₀,d₁]

theorem full : Full E rim d₀ states := by
  intro c
  simpa [states,Fiber] using (fixed_iff c).symm

theorem nd : states.Nodup := by
  have ne : d₀ ≠ d₁ := fun e => different (congrArg mask e)
  simp [states,ne]

theorem support : ∀ i, ¬ rim i → i ∈ vertices := fun i _ => listed i

theorem two_masks : TwoMasks E rim d₀ (mask d₀) (mask d₁) := by
  intro c hc sc
  exact ((fixed_iff _).mp ⟨hc,sc⟩).imp (congrArg mask) (congrArg mask)

theorem mixed : Mixed (mask d₀) (mask d₁) := ⟨x,z,by decide⟩

theorem crossing : Within E rim snd d₀ d₁ := by
  have change : Actual E rim d₀ d₁ := by
    refine ⟨ok₀.1,x,C,D,by decide,.inl rfl,?_,internal.symm⟩
    intro i path pin
    have ne := (actual_changes (show C ≠ D from by decide) i).mpr path
    rw [internal] at ne
    exact ne (ok₁.2 i pin).symm
  exact ⟨change,by funext i; cases i <;> rfl⟩

theorem across : Crosses E rim d₀ := ⟨d₀,d₁,ok₀.2,crossing.1,different⟩

variable {c : V → Color}

theorem weights (hc : Fiber c) :
    Sieve.count states (IsRow c fst) = 1 ∧
    Sieve.count states (IsRow c snd) = 2 ∧
    Sieve.count states (IsRow c parity) = 1 := by
  have one : projection fst d₀ ≠ projection fst d₁ := different
  have alt : projection parity d₀ ≠ projection parity d₁ :=
    fun eq => different (congrArg mask (projection_inj (r := snd) (s := parity)
      (by decide) crossing.2 eq))
  have zero (P : (V → Color) → Prop) : Sieve.count [] P = 0 := rfl
  rcases (fixed_iff c).mp hc with rfl | rfl <;>
    simp [states,count_push,zero,IsRow,one,Ne.symm one,crossing.2,alt,Ne.symm alt]

theorem bits (hc : Fiber c) :
    freeCount support E c fst = 0 ∧ freeCount support E c snd = 1 ∧
      freeCount support E c parity = 0 := by
  have w := weights hc
  have mc := (full c).mpr hc
  rw [row_count support full nd mc,row_count support full nd mc,row_count support full nd mc] at w
  have inj : ∀ i j : Nat, 2 ^ i = 2 ^ j → i = j :=
    fun _ _ => (Nat.pow_right_inj (a := 2) (by decide)).mp
  exact ⟨inj _ 0 w.1,inj _ 1 w.2.1,inj _ 0 w.2.2⟩

theorem no_exit (hc : Fiber c) : ¬ Clauses.Exit (probes E rim c vertices xseat d₀) := by
  rintro ⟨σ,h⟩
  have state := valid hc.1 σ
  exact (avoids_jam edge_table σ).mp h (jam
    ⟨state.1,fun i p => (state.2.1 i p).trans (hc.2 i p)⟩)

theorem response_zero (hc : Fiber c) {L : List (Key E rim c)}
    (unique : L.Nodup) (all : ∀ i, i ∈ L) (t : Key E rim c → Bool) :
    SignCube.response L t (probes E rim c vertices xseat d₀) = 0 :=
  byContradiction fun ne => no_exit hc (SignCube.response_exit unique all ne)

theorem minimal_cover (hc : Fiber c) {L : List (Key E rim c)} (unique : L.Nodup) :
    ∃ M, M.Sublist (probes E rim c vertices xseat d₀) ∧ M.Nodup ∧
      ¬ Clauses.Exit M ∧ Clauses.Irredundant M ∧
      Sieve.count L (fun i => Clauses.Used i M) < M.length :=
  Clauses.tarsi_core unique (no_exit hc)


/-- 在另一种投影下重建命名、基准着色与阻挡条件，保持端点的物理位置。 -/
theorem jam_for (R : Reading) (hc : Fiber c) :
    Jam E xseat (rename R ∘ d₀) (rename R ∘ c) := by
  obtain ⟨l,h,i,j,u,a,w,z',e⟩ := jam hc
  have carry := fun a b i j => (Kempe.link_relabel_iff (rename_inj R) E c a b i j).mpr
  exact ⟨carry _ _ _ _ l,carry _ _ _ _ h,i,j,carry _ _ _ _ u,congrArg (rename R) a,
    carry _ _ _ _ w,congrArg (rename R) z',e⟩

abbrev Switch (R : Reading) (c : V → Color) := Key E rim (rename R ∘ c)

noncomputable def events (R : Reading) (c : V → Color) :=
  probes E rim (rename R ∘ c) vertices xseat (rename R ∘ d₀)

theorem realize_for (R : Reading) (hc : Fiber c) (σ : Switch R c → Bool) :
    ∃ f, Fiber f ∧ realize E rim (rename R ∘ c) σ = rename R ∘ f := by
  let moved := realize E rim (rename R ∘ c) σ
  have eq : moved = rename R ∘ (rename R ∘ moved) := (rename_comp R _).symm
  have step : Cell E rim (rename R ∘ c) (rename R ∘ (rename R ∘ moved)) := by
    rw [rename_comp]
    exact valid (rename_proper R hc.1) σ
  obtain ⟨pr,sc,_⟩ := (rename_cell R).mp step
  exact ⟨_,⟨pr,fun i p => (sc i p).trans (hc.2 i p)⟩,eq⟩

theorem no_exit_for (R : Reading) (hc : Fiber c) : ¬ Clauses.Exit (events R c) := by
  rintro ⟨σ,h⟩
  obtain ⟨f,hf,eq⟩ := realize_for R hc σ
  have no := (avoids_jam edge_table σ).mp h
  rw [eq] at no
  exact no (jam_for R hf)

theorem response_zero_for (R : Reading) (hc : Fiber c) {L : List (Switch R c)}
    (unique : L.Nodup) (all : ∀ i, i ∈ L) (t : Switch R c → Bool) :
    SignCube.response L t (events R c) = 0 :=
  byContradiction fun ne => no_exit_for R hc (SignCube.response_exit unique all ne)


/-- 任何同一见证若同时覆盖两份实现，其 BC 路就在二者交集中可行。
    实例没有这样的共同路径。 -/
theorem disjoint_tests (R : Reading) {T : Box V}
    (m : T ∈ tests E vertices xseat (rename R ∘ d₀))
    (left : Fits T (rename R ∘ d₀)) (right : Fits T (rename R ∘ d₁)) : False := by
  obtain ⟨P,h,k⟩ := List.mem_flatMap.mp m
  obtain ⟨Q,_,rfl⟩ := List.mem_map.mp k
  obtain ⟨W,j,rfl⟩ := List.mem_map.mp h
  have walk : Kempe.Walk E W q s := (Clauses.mem_restrict.mp j).2
  apply reroute.1
  refine Fixed.stay_inside walk (fun i path => ?_)
  have one : rename R (d₀ i) = rename R B ∨ rename R (d₀ i) = rename R C :=
    (left i).1 path.ends
  have alt : rename R (d₁ i) = rename R B ∨ rename R (d₁ i) = rename R C :=
    (right i).1 path.ends
  exact ⟨one.imp (fun e => rename_inj R e) (fun e => rename_inj R e),alt.imp (fun e => rename_inj R e) (fun e => rename_inj R e)⟩

theorem fires_unique (R : Reading) (hc : Fiber c)
    {A : Clauses.Event (Switch R c)} (m : A ∈ events R c)
    {σ τ : Switch R c → Bool} (a : Clauses.Fires A σ) (b : Clauses.Fires A τ) : σ = τ := by
  obtain ⟨T,tm,rfl⟩ := List.mem_map.mp m
  obtain ⟨h,g⟩ := Clauses.mem_restrict.mp tm
  have left := (fits_iff T σ).mpr ⟨g,a⟩
  have right := (fits_iff T τ).mpr ⟨g,b⟩
  obtain ⟨f,hf,ef⟩ := realize_for R hc σ
  obtain ⟨j,hj,ej⟩ := realize_for R hc τ
  rw [ef] at left
  rw [ej] at right
  apply encoding_inj E rim (rename R ∘ c)
  rw [ef,ej]
  rcases (fixed_iff _).mp hf with rfl|rfl <;> rcases (fixed_iff _).mp hj with rfl|rfl
  · rfl
  · exact (disjoint_tests R h left right).elim
  · exact (disjoint_tests R h right left).elim
  · rfl


theorem minimal_size (R : Reading) (hc : Fiber c)
    {M : List (Clauses.Event (Switch R c))}
    (sub : M.Sublist (events R c)) (unique : M.Nodup)
    (bad : ¬ Clauses.Exit M) (ir : Clauses.Irredundant M) :
    M.length = 2 ^ freeCount support E c R := by
  let pick := fun σ => choose (Clauses.blocked bad σ)
  have spec (σ) : pick σ ∈ M ∧ Clauses.Fires (pick σ) σ := choose_spec (Clauses.blocked bad σ)
  have inj : Function.Injective pick := by
    intro σ τ eq
    exact fires_unique R hc (sub.subset (spec σ).1) (spec σ).2 (eq.symm ▸ (spec τ).2)
  let L := ids support E (rename R ∘ c)
  let cube := Fixed.switchCube L
  have ndCube : cube.Nodup := Fixed.cube_nodup (ids_nd _ _ _)
  have all : ∀ σ, σ ∈ cube := Fixed.cube_total (ids_all _ _ _)
  have lo : M.length ≤ cube.length := by
    have inside : M ⊆ cube.map pick := by
      intro A m
      obtain ⟨σ,_,privateAt⟩ := ir A m
      exact List.mem_map.mpr ⟨σ,all σ,privateAt _ (spec σ).1 (spec σ).2⟩
    simpa only [List.length_map] using unique.length_le_of_subset inside
  have hi := OrbitCount.size_le ndCube pick (fun _ _ h => inj h) (ys := M) (fun σ _ => (spec σ).1)
  exact (Nat.le_antisymm lo hi).trans (Fixed.cube_length L)

theorem exact_cover (R : Reading) (hc : Fiber c) :
    ∃ M, M.Sublist (events R c) ∧ M.Nodup ∧ ¬ Clauses.Exit M ∧ Clauses.Irredundant M ∧
      Sieve.count (ids support E (rename R ∘ c)) (fun i => Clauses.Used i M) < M.length ∧
      M.length = 2 ^ freeCount support E c R := by
  obtain ⟨M,sub,unique,bad,ir,lt⟩ := Clauses.tarsi_core
    (ids_nd support E (rename R ∘ c)) (no_exit_for R hc)
  exact ⟨M,sub,unique,bad,ir,lt,minimal_size R hc sub unique bad ir⟩

/-- 可动的第二位组确有两条不可互相替代的事件，仍然没有出口。 -/
theorem two_event_cover (hc : Fiber c) :
    ∃ M, M.Sublist (events snd c) ∧ M.Nodup ∧ ¬ Clauses.Exit M ∧
      Clauses.Irredundant M ∧ M.length = 2 := by
  obtain ⟨M,sub,unique,bad,ir,_,size⟩ := exact_cover snd hc
  rw [(bits hc).2.1] at size
  exact ⟨M,sub,unique,bad,ir,size⟩


/-- 此处的零值不只出现在没有自由位的组。用实际非空的方向，消去冗余
    事件前后所得的带符号出口和仍然同时为零。 -/
theorem nonempty_frequency (hc : Fiber c) :
    let L := ids support E (rename snd ∘ c)
    let t := fun _ : Switch snd c => true
    L.Nodup ∧ (∀ i, i ∈ L) ∧ (∃ i ∈ L, t i = true) ∧
      SignCube.response L t (events snd c) = 0 ∧
      ∃ M, M.Sublist (events snd c) ∧ M.Nodup ∧ Clauses.Irredundant M ∧ M.length = 2 ∧
        SignCube.response L t M = 0 := by
  let L := ids support E (rename snd ∘ c)
  have nl : L.Nodup := ids_nd _ _ _
  have all : ∀ i, i ∈ L := ids_all _ _ _
  have len : L.length = 1 := (bits hc).2.1
  have nz : ∃ i, i ∈ L := by
    cases eq : L with
    | nil => simp [eq] at len
    | cons i xs => exact ⟨i,by simp⟩
  obtain ⟨i,m⟩ := nz
  obtain ⟨M,sub,unique,bad,ir,size⟩ := two_event_cover hc
  exact ⟨nl,all,⟨i,m,rfl⟩,response_zero_for snd hc nl all _,M,sub,unique,ir,size,
    byContradiction fun ne => bad (SignCube.response_exit nl all ne)⟩

end Xinghan.JamWitness
