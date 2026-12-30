import IncomingHeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

def atFirst (P : I → I → Prop) (B : I → Bool) (i : I) : ℤ :=
  if shuts P i ∧ B i = true then 0 else 1

def profileSum (S : Finset I) (g : (I → Bool) → I → ℤ) : ℤ :=
  ∑ B, ∏ j ∈ S, g B j

lemma peel_bit {S : Finset I} (m : i ∈ S) (g : (I → Bool) → I → ℤ) (c : ℤ)
    (one : ∀ B, g B i + g (toggleBit i B) i = c)
    (off : ∀ B, ∀ j ∈ S, j ≠ i → g (toggleBit i B) j = g B j) :
    2 * profileSum S g = c * profileSum (S.erase i) g := by
  let t : Equiv.Perm (I → Bool) := ⟨toggleBit i,toggleBit i,toggle_back i,toggle_back i⟩
  have r : profileSum S g = ∑ B, ∏ j ∈ S, g (toggleBit i B) j :=
    (Equiv.sum_comp t (fun B => ∏ j ∈ S, g B j)).symm
  conv_lhs =>
    rw [two_mul]
    rhs
    rw [r]
  rw [profileSum,profileSum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [← Finset.prod_erase_mul _ _ m,← Finset.prod_erase_mul _ (g (toggleBit i B)) m]
  have q : (∏ j ∈ S.erase i, g (toggleBit i B) j) = ∏ j ∈ S.erase i, g B j :=
    Finset.prod_congr rfl fun j h => off B j (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1
  rw [q,←mul_add,one,mul_comm]

theorem peel_all (z : DiskOrder P) (S : Finset I) :
    profileSum S (fun B => localFactor B (passed z B)) = profileSum S (atFirst P) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|q
    · simp [profileSum]
    obtain ⟨i,m,r⟩ := free_incoming z q
    let k : ℤ := if shuts P i then 1 else 2
    have a := peel_bit m (fun B => localFactor B (passed z B)) k
      (fun B => local_total z B i) (fun B j h d => local_far z B d (r j h))
    have b := peel_bit m (atFirst P) k
      (fun B => by by_cases t : shuts P i <;> cases e : B i <;> simp [k,atFirst,toggleBit,t,e])
      (fun B j _ d => by simp [atFirst,toggleBit,d])
    rw [ih _ (Finset.erase_ssubset m)] at a
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (a.trans b.symm)

end Xinghan.Plane
