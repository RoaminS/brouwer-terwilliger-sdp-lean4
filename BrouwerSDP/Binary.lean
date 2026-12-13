module
public import BrouwerSDP.Characters

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

open Finset
namespace BrouwerSDP
set_option maxHeartbeats 1500000
private theorem pick {α : Type} {S : Finset α} {k : ℕ} (h : k ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = k := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨T,ht,t⟩ := ih (S := S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hn : x ∉ T := fun a => (mem_erase.mp (ht a)).1 rfl
    exact ⟨insert x T,insert_subset hx (ht.trans (erase_subset _ _)), by rw [card_insert_of_notMem hn,t]⟩

theorem A_17_6 {M : ℕ} (H : IsBinaryCode 17 6 M) : M ≤ 340 := by
  obtain ⟨D,sz,g,e⟩ := reduce_even H
  by_contra! h
  obtain ⟨C,sub,hc⟩ := pick (show 341 ≤ D.card by omega)
  have good : Good C 6 := fun x hx y hy => g x (sub hx) y (sub hy)
  have up : ∀ x ∈ C, ∑ y ∈ C, poly (distB x y) ≤ (122880:ℤ) := by
    intro x hx
    have v : ∀ y ∈ C, poly (distB x y) ≤
        (if x = y then 92160 else 0) + 6144 * bonus (distB x y) := by
      intro y hy
      by_cases ne : x = y
      · subst y; simp [distB,poly,bonus]; all_goals norm_num
      rw [if_neg ne]
      have a := good x hx y hy ne
      have b := agree_size x y
      have c := e x (sub hx)
      have d := e y (sub hy)
      have f := dist_eq x y
      have s : distB x y = 6 ∨ distB x y = 8 ∨ distB x y = 10 ∨
          distB x y = 12 ∨ distB x y = 14 ∨ distB x y = 16 := by omega
      rcases s with r|r|r|r|r|r <;> rw [r] <;> decide
    refine (sum_le_sum v).trans ?_
    rw [sum_add_distrib, sum_ite_eq, if_pos hx, ← mul_sum]
    have := pack good x
    omega
  have U := sum_le_sum up
  rw [sum_const, hc, nsmul_eq_mul] at U
  have l (k : ℕ) := char_pos hc k univ (fun _ => 1) (fun _ => Or.inl rfl)
  have l2 := l 2
  have l4 := l 4
  have n : (univ : Finset Coord).card = 18 := by simp [Coord]
  simp only [n, one_mul] at l2 l4
  norm_num [Nat.descFactorial] at l2 l4
  simp only [← identityB, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc] at U
  omega

theorem A_18_6 {M : ℕ} (H : IsBinaryCode 18 6 M) : M ≤ 680 := by
  obtain ⟨D,sz,g⟩ := H
  let f := fun (x : Word 18) (i : Fin 17) => x i.succ
  have step (b : Bool) : (D.filter fun x => x 0 = b).card ≤ 340 := by
    let C := D.filter fun x => x 0 = b
    have rest : ∀ x ∈ C, ∀ y ∈ C, distB (f x) (f y) = distB x y := by
      intro x hx y hy
      have H' (n : ℕ) (u v : Word n) :
          distB u v = ∑ i, if u i ≠ v i then 1 else 0 := by rw [← sum_filter]; simp [distB]
      rw [H',H', Fin.sum_univ_succ (n := 17)]
      simp [f,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
    have inj : Set.InjOn f (↑C) := by
      intro x hx y hy eq
      by_contra ne
      have v := g x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne
      rw [← rest x hx y hy,eq] at v
      simp [distB] at v
    apply A_17_6
    refine ⟨C.image f,card_image_of_injOn inj,?_⟩
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [rest u hu v hv]
    exact g u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 (fun e => ne (congrArg f e))
  have a := step true
  have b := step false
  have t := card_filter_add_card_filter_not (s := D) (fun x => x 0 = true)
  simp only [Bool.not_eq_true] at t
  omega

end BrouwerSDP
