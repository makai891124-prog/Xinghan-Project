import RimProbeRadialPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}
variable {s r : Fin 6} {t : Six} {c : Hue}
variable {R : V → V → Prop} {x : V} {S : Finset V} {f : V → Hue}

def alone (a : I → Hue) (i : I) : Prop :=
  ∀ j, a j = a i → j = i

variable [Fintype I]

def bucket (a : I → Hue) (c : Hue) := Finset.univ.filter fun i => a i = c

lemma bucket_mem {a : I → Hue} {i : I} :
    i ∈ bucket a c ↔ a i = c := by simp [bucket]

lemma bucket_size_one {a : I → Hue} {i : I} (m : a i = c) :
    (bucket a c).card = 1 ↔ alone a i := by
  constructor
  · intro u j e
    obtain ⟨v,d⟩ := Finset.card_eq_one.mp u
    have l := bucket_mem.mpr (e.trans m)
    have k := bucket_mem.mpr m
    rw [d,Finset.mem_singleton] at l k
    exact l.trans k.symm
  intro q
  apply Finset.card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  rw [bucket_mem,Finset.mem_singleton]
  exact ⟨fun e => q j (e.trans m.symm),fun h => h ▸ m⟩

theorem bucket_singles (a : I → Hue) :
    (∑ i, if alone a i then (1:ℤ) else 0) =
      ∑ c, if (bucket a c).card = 1 then 1 else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ a (fun i => if alone a i then (1:ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro d _
  change (∑ i ∈ bucket a d, if alone a i then (1:ℤ) else 0) = _
  split
  · rename_i k
    obtain ⟨v,r⟩ := Finset.card_eq_one.mp k
    have m : v ∈ bucket a d := by rw [r];simp
    rw [r,Finset.sum_singleton,ite_eq_left ((bucket_size_one (bucket_mem.mp m)).mp k)]
  rename_i k
  exact Finset.sum_eq_zero fun i m =>
    ite_eq_right (mt (bucket_size_one (bucket_mem.mp m)).mpr k)

lemma bucket_total (a : I → Hue) :
    (∑ c, ((bucket a c).card:ℤ)) = (Fintype.card I : ℤ) := by
  have h := Finset.sum_fiberwise Finset.univ a (fun _ => (1:ℤ))
  simpa only [bucket,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] using h

end Frontier

end Xinghan.Plane
