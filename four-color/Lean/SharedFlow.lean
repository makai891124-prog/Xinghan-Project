import SharedPairs
import SharedPatch
import SharedSigns

/-!
# 两个方向的变化必须穿过同一真实顶点

先用固定空间面片上的抵消排除一类负方格。再把四位取等时的读数
提前到第三次操作使用的根分量，所有背景保持同一顶点。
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

variable {outer : List (Ten.Edge V)}

/-- 一个有符号面片将 i 的对边减去 j 的对边。若剩余边界只变了势，
    这对分量的差就不可能在第一次更新中从 5 跳到 -5。 -/
theorem Setup.no_patch_orbit (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) (patch : P.Patch fs [i] [j] outer)
    (pot : Flux.Integrates (fun u z => (u,z) ∈ outer)
      (fun u z => P.weight σ u z - P.weight (toggleAt i σ) u z)) :
    ¬ P.orbit4 fs T σ i j := by
  intro orb
  obtain ⟨_,_,_,_,_,_,si,ti,sj,tj,_⟩ := orb.1
  have k := P.patch_potential hs ht surface patch pot
  simp [si,ti,sj,tj] at k

theorem Setup.no_patch_cross (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (hs : P.live σ) (ht : P.live (toggleAt j σ)) (patch : P.Patch fs [i] [] outer)
    (pot : Flux.Integrates (fun u z => (u,z) ∈ outer)
      (fun u z => P.weight σ u z - P.weight (toggleAt j σ) u z)) :
    P.crossNet fs σ i j = 0 := by
  have k := P.patch_potential hs ht surface patch pot
  simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at k
  have eq : P.net fs (toggleAt j σ) i = P.net fs σ i := by omega
  simp [Setup.crossNet,eq]

theorem Setup.patch_jump (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) (patch : P.Patch fs [i] [j] outer)
    (orb : P.orbit4 fs T σ i j) :
    lineSum (fun u z => P.weight σ u z - P.weight (toggleAt i σ) u z) outer = 10 := by
  obtain ⟨_,_,_,_,_,_,si,ti,sj,tj,_⟩ := orb.1
  rw [← P.patch_change hs ht surface patch]
  simp [si,ti,sj,tj]

/-- 一个固定顶点在时刻 2 属于 C。下一步根命中恰好在时刻 3 写入 D。 -/
theorem Setup.early_hit (P : Setup G v x l f c) (h : P.live σ)
    (e : P.collar i u z) (d : stamp (P.history σ u) 0) :
    Fixed.runHit G v x f (P.start σ) 2 u ↔ P.half σ u = f C := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have stage : Roles.Step (P.history σ u 2) (P.history σ u 3)
      (Fixed.runHit G v x f (P.start σ) 2 u) :=
    Fixed.role5_step P.wheel ok.1 (Twin.chart_of_same P.chart ok.2.1) h.1 u 2 (by decide)
  have c2 : P.history σ u 2 = C := ((P.collar_clock h e).marks 0).1.mpr d
  rw [ac_transition stage (.inr c2),← (P.mid_three h e).1]
  exact ⟨fun k => k.mp c2,fun k => iff_of_true c2 k⟩

def Setup.sensor (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (i : K G v x l c) (u : V) : Prop :=
  P.reads fs i u ∧ Reach (cut G v).edge c u (x Seat.r) ∧
  (∃ z, (u,z) ∈ fs.flatMap (P.collarAt i)) ∧
  ∀ s, (stamp (P.history s u) 0 ∧ stamp (P.history s u) 7) ∧
    (Fixed.runHit G v x f (P.start s) 2 u ↔ P.half s u = f C) ∧
    (Ten.middle (stamp (P.history s u)) 3 ∨ Ten.middle (stamp (P.history s u)) 4)

theorem Setup.read_corner (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) (mi : i ∈ P.bc)
    (R : P.ring fs i a b d e) (div : P.divided σ a b d e)
    (reader : P.reads fs i a) : P.sensor fs i a := by
  have ab := (P.ring_edges surface R).1
  obtain ⟨off,way⟩ := P.cannot_hide surface tight mi R div
  refine ⟨reader,way,⟨b,R.mem_iff.mpr (by simp)⟩,?_⟩
  intro s
  have live := tight.1 s
  have val := P.locked_seven (tight.1 σ) live ab off div.1 div.2.1
  have test := P.mid_three live ab
  exact ⟨val,P.early_hit live ab val.1,middle_cases (P.collar_clock live ab).sparse
    (P.collar_avoid live ab) val.1 val.2 ((reader.1 s).symm.imp test.1.mpr test.2.mpr)⟩

theorem Setup.find_sensor (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs) (mi : i ∈ P.bc) :
    ∃ u, P.sensor fs i u := by
  obtain ⟨s,a,b,d,e,R,div,_,law,choices⟩ := P.single_reader bad surface tight mi
  rcases choices with ⟨r,_⟩|⟨r,_⟩
  · exact ⟨a,P.read_corner surface tight mi R div r⟩
  have nz : P.net fs s i ≠ 0 := by
    rw [law]
    obtain ⟨ab,_,de,_⟩ := P.ring_edges surface R
    rw [← P.flag_read (tight.1 s) ab,← P.flag_read (tight.1 s) de]
    have mid := div.2.2.2.2.1
    have ca := (P.collar_clock (tight.1 s) ab).sparse
    have cd := (P.collar_clock (tight.1 s) de).sparse
    rcases mid with ⟨m,n⟩|⟨m,n⟩
    · have k : ¬ stamp (P.history s d) 3 := fun t => (cd 3 t).1 n
      simp [Setup.atThree,m,k]
    · have k : ¬ stamp (P.history s a) 3 := fun t => (ca 3 t).1 m
      simp [Setup.atThree,n,k]
  have other := P.rotate_ring (P.rotate_ring R)
  exact ⟨d,P.read_corner surface tight mi other
    (P.ring_divided (tight.1 s) surface other nz div.2.2.1) r⟩


def Setup.hitTwo (P : Setup G v x l f c) (s : Bits G v x l c) (u : V) :=
  Fixed.runHit G v x f (P.start s) 2 u

theorem Setup.hit_reads (P : Setup G v x l f c) (watch : P.sensor fs i u)
    (s t : Bits G v x l c) :
    (P.hitTwo s u ↔ P.hitTwo t u) ↔ P.net fs s i = P.net fs t i := by
  have ne : f B ≠ f C := fun h => nomatch P.chart.separate h
  rw [Setup.hitTwo,Setup.hitTwo,(watch.2.2.2 s).2.1,(watch.2.2.2 t).2.1,
    watch.1.2.2]
  rcases watch.1.1 s with a|a <;> rcases watch.1.1 t with b|b <;>
    simp [a,b,ne,Ne.symm ne]

/-- 同一对的两个坐标在任何背景下都控制这个固定顶点。 -/
theorem Setup.hit_parity (P : Setup G v x l f c) (tight : P.tight fs)
    (watch : P.sensor fs i u) (mi : i ∈ P.bc) (mj : j ∈ P.bc)
    (pair : ∀ s, P.net fs s i + P.net fs s j = 5) (s : Bits G v x l c) :
    (P.hitTwo (toggleAt i s) u ↔ ¬ P.hitTwo s u) ∧
    (P.hitTwo (toggleAt j s) u ↔ ¬ P.hitTwo s u) ∧
    (P.hitTwo (toggleAt j (toggleAt i s)) u ↔ P.hitTwo s u) := by
  have diff (t r : Bits G v x l c) (ne : P.net fs r i ≠ P.net fs t i) :
      P.hitTwo t u ↔ ¬ P.hitTwo r u := by
    have notSame := mt (P.hit_reads watch r t).mp ne
    exact ⟨fun h g => notSame (iff_of_true g h),
      fun n => byContradiction fun k => notSame (iff_of_false n k)⟩
  have step (r) : P.hitTwo (toggleAt j r) u ↔ ¬ P.hitTwo r u := by
    apply diff
    have x := pair r
    have y := pair (toggleAt j r)
    have z := P.flips_load tight mj r
    omega
  have first := diff _ _ (P.flips_load tight mi s)
  exact ⟨first,step s,(step _).trans ((not_congr first).trans not_not)⟩

theorem Setup.pair_loop (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs)
    (mi : i ∈ P.bc) (mj : j ∈ P.bc) (ne : j ≠ i)
    (pair : ∀ s, P.net fs s i + P.net fs s j = 5) (s : Bits G v x l c) :
    P.crossNet fs s i j = -25 ∧ P.squareLoop fs (fun _ => True) s i j := by
  have value (r) (k) (m : k ∈ P.bc) :
      P.net fs r k = if r k ≠ P.out r k then 5 else 0 := by
    obtain ⟨eq,bin,_⟩ := tight.2.2 r k m
    split
    next act => exact eq.mpr act
    next off => exact bin.resolve_left (mt eq.mp off)
  have sign (r) : signProd P.out i j r = -1 := by
    have a := value r i mi
    have b := value r j mj
    have c := pair r
    unfold signProd spin
    split at a <;> split at b <;> rename_i g h <;> simp [g,h] <;> omega
  have fix (t : Bits G v x l c) (_ : True) (k) (m : k ∈ P.bc) :
      True ∧ P.out (toggleAt k t) k = P.out t k := by
    refine ⟨trivial,?_⟩
    have a := value t k m
    have b := value (toggleAt k t) k m
    have ch := P.flips_load tight m t
    rw [show toggleAt k t k = !t k from ReturnOrder.set_at _ _ _] at b
    cases p : t k <;> cases q : P.out t k <;> cases g : P.out (toggleAt k t) k <;>
      simp [p,q,g] at a b ⊢ <;> omega
  have turn : Turns P.out i j s := by simp [Turns,faceTotal,sign]
  have loop := P.loop_of_turns (T := fun _ => True) surface (fun t _ => tight.1 t)
    (fun r _ => value r) fix mi mj ne (σ := s) trivial turn
  refine ⟨?_,loop⟩
  rcases loop with a|a
  · exact P.orbit_cross a
  · rw [Setup.crossNet,Int.mul_comm]; exact P.orbit_cross a


end Xinghan.Joint
