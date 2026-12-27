import TwelveIntegral
import TwelveOuterSum

/-!
把每个跨边的传递量分成同侧行列式和异侧读数。先按真实面配对，
再按对边求和，允许同一对边在不同面上读到不同的第三点。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}


noncomputable def Setup.oppPass (P : Setup G v x l f c)
    (σ : Bits G v x l c) (a b y : V) : Int :=
  if P.alignedAt σ a then 0 else
    passEdge (P.history σ a) (P.history σ y) - passEdge (P.history σ b) (P.history σ y)

theorem Setup.pass_parts (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (my : P.owner y = some i) (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    P.bridgeField σ i a y - P.bridgeField σ i b y =
      P.sameDet σ a b + P.oppPass σ a b y := by
  have oa : P.owner a ≠ some i := fun h => ab.1 (P.owner_tag h).1
  have ob : P.owner b ≠ some i := fun h => ab.2.1 (P.owner_tag h).1
  simp only [Setup.bridgeField,oa,ob,my,ite_false,ite_true,Setup.sameDet,Setup.oppPass]
  by_cases s : P.alignedAt σ a
  · simp only [s,ite_true,Int.add_zero]
    rcases P.coincide hs ab s with p|p
    · exact P.bridge_pass hs go ab ya by' my p.1 p.2
    · have h := P.bridge_pass hs go (P.collar_symm ab) ((cut G v).symm by')
        ((cut G v).symm ya) my p.1 p.2
      unfold Setup.syncDet at h ⊢
      omega
  · simp [s]

/-- 两份轨迹共用同一个顶点势。两侧的传递量在内边严格抵消，
对边异侧读数的局部代价控制两份内项的代数和。 -/
theorem Setup.pair_bound (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (cost pot : V → Int) (nonneg : ∀ u, 0 ≤ cost u)
    (bound : ∀ a b y, P.collar i a b → P.owner y = some i →
      (cut G v).edge y a → (cut G v).edge b y →
      (P.oppPass σ a b y + P.oppPass τ a b y - (pot a - pot b)).natAbs ≤ cost a) :
    2 * (P.innerSum fs σ i true + P.innerSum fs τ i true).natAbs ≤
      lineSum (fun a _ => cost a) (fs.flatMap (P.collarAt i)) := by
  let sign (p : Bool) (k : Int) := if p then k else -k
  let R (p : Bool) (a b : V) := sign p (P.bridgeField σ i a b + P.bridgeField τ i a b)
  let Q (p : Bool) (a b : V) :=
    sign p (P.sameDet σ a b + P.sameDet τ a b - (pot b - pot a)) - cost a
  have le (p : Bool) : lineSum (Q p) (fs.flatMap (P.collarAt i)) ≤ 0 := by
    apply P.charge_le surface i (R p)
    · intro a b
      have := P.bridge_skew σ i a b
      have := P.bridge_skew τ i a b
      unfold R sign
      split <;> omega
    · intro a b oa ob
      simp [R,sign,Setup.bridgeField,oa,ob]
    · intro y a b face ya ab by' my oa ob
      have e := P.mem_collar surface (P.link_edge surface face my oa ob)
      have t := bound a b y e my ya by'
      have h := P.pass_parts hs go e my ya by'
      have k := P.pass_parts ht go' e my ya by'
      have := nonneg a
      unfold Q R sign
      split <;> omega
    · intro u y z uy yz zu off my mz
      have h := P.bridge_two hs go uy yz zu off my mz
      have k := P.bridge_two ht go' uy yz zu off my mz
      unfold R sign
      split <;> omega
  have total (p : Bool) (L : List (Ten.Edge V)) :
      lineSum (Q p) L = sign p (lineSum (P.sameDet σ) L + lineSum (P.sameDet τ) L -
        lineSum (fun a b => pot b - pot a) L) - lineSum (fun a _ => cost a) L := by
    induction L with
    | nil => simp [lineSum,sign]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih]
      unfold Q sign
      split <;> omega
  have up := le true
  have down := le false
  rw [total,P.inner_on_collar hs surface go,P.inner_on_collar ht surface go',
    P.collar_gradient hs surface i pot] at up down
  simp only [sign,ite_true,ite_false,Bool.false_eq_true] at up down
  omega

end Xinghan.Joint
