module
public import BrouwerSDP.Harmonic

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

namespace BrouwerSDP
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev Row := ℕ → ℤ
def gram : List Row → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | u :: us, a, b => u a * u b + gram us a b

theorem gram_sym (L : List Row) (a b : ℕ) : gram L a b = gram L b a := by
  induction L with
  | nil => rfl
  | cons u us ih => simp only [gram, ih, mul_comm (u a)]

theorem gram_pos {α : Type} {C : Finset α} {K : α → α → ℤ}
    (p : Pos C K) (f : α → ℕ) (L : List Row) :
    Pos C (fun y z => gram L (f y) (f z) * K y z) := by
  induction L with
  | nil => intro u; simp [gram]
  | cons v vs ih =>
    simp only [gram, add_mul]
    exact (p.weight (fun y => v (f y))).add ih

def L0 : List Row := [
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 182 | 3 => -448 | 4 => 88 | 5 => 0 | 6 => 6 | _ => -2),
  (fun a => match a with | 0 => 2948 | 1 => 2652 | 2 => -10196 | 3 => 2046 | 4 => 31699 | 5 => -1911 | 6 => -3489 | _ => 312),
  (fun a => match a with | 0 => -6294 | 1 => -2496 | 2 => 8326 | 3 => 3105 | 4 => -1399 | 5 => -76995 | 6 => -354 | _ => -944),
  (fun a => match a with | 0 => -450278 | 1 => 715794 | 2 => -244359 | 3 => -115989 | 4 => -87109 | 5 => -16089 | 6 => 27547 | _ => 4390),
  (fun a => match a with | 0 => -6158 | 1 => -20217 | 2 => -16143 | 3 => -14865 | 4 => -15117 | 5 => -14376 | 6 => -13051 | _ => 1102765),
  (fun a => match a with | 0 => 798186 | 1 => -25506 | 2 => -1124094 | 3 => -532642 | 4 => -397125 | 5 => -200503 | 6 => 126928 | _ => -26201),
  (fun a => match a with | 0 => 8447474 | 1 => 7313982 | 2 => 4906890 | 3 => 1985500 | 4 => -5378 | 5 => -318712 | 6 => -328175 | _ => 271750)]
def L1 : List Row := [
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => -3 | 5 => 0 | 6 => 3 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => -7 | 3 => 14 | 4 => -6 | 5 => 0 | 6 => -6 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 2416 | 2 => -13864 | 3 => 17249 | 4 => 26888 | 5 => -31707 | 6 => 29815 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 16702 | 2 => -34508 | 3 => 14310 | 4 => 33733 | 5 => 90105 | 6 => 39725 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 220630 | 2 => -129416 | 3 => -94837 | 4 => -45690 | 5 => -45093 | 6 => -29939 | _ => 0),
  (fun a => match a with | 0 => 868316 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 868316),
  (fun a => match a with | 0 => 0 | 1 => -1101734 | 2 => -1263262 | 3 => -700732 | 4 => -185094 | 5 => -89673 | 6 => -21168 | _ => 0)]
def L2 : List Row := [
  (fun a => match a with | 0 => -46 | 1 => -1743 | 2 => 6669 | 3 => -6420 | 4 => -12373 | 5 => 12975 | 6 => -14795 | _ => 0),
  (fun a => match a with | 0 => 414 | 1 => 15192 | 2 => -23640 | 3 => 433 | 4 => 14411 | 5 => 50477 | 6 => 19580 | _ => 0),
  (fun a => match a with | 0 => 155022 | 1 => 46133 | 2 => -103597 | 3 => -74234 | 4 => -37261 | 5 => -42214 | 6 => -26259 | _ => 0),
  (fun a => match a with | 0 => -170420 | 1 => 200280 | 2 => -67751 | 3 => -64699 | 4 => -45672 | 5 => -61132 | 6 => -40948 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 781766),
  (fun a => match a with | 0 => -765558 | 1 => -1324878 | 2 => -1171041 | 3 => -649189 | 4 => -170659 | 5 => -82430 | 6 => -17226 | _ => 0)]
def L3 : List Row := [
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => -1064 | 3 => -3545 | 4 => -4096 | 5 => 12602 | 6 => -3552 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => -10448 | 3 => -34815 | 4 => -40223 | 5 => -33585 | 6 => -34885 | _ => 0),
  (fun a => match a with | 0 => 425774 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 425774 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 425774)]
def L4 : List Row := [
  (fun a => match a with | 0 => -353 | 1 => -40 | 2 => -706 | 3 => -2065 | 4 => -2330 | 5 => 6076 | 6 => -2013 | _ => 0),
  (fun a => match a with | 0 => -11419 | 1 => -16125 | 2 => -5882 | 3 => -17214 | 4 => -19426 | 5 => -20311 | 6 => -16783 | _ => 0),
  (fun a => match a with | 0 => 5695 | 1 => -40561 | 2 => 2493 | 3 => 7295 | 4 => 8232 | 5 => 8344 | 6 => 7112 | _ => 0),
  (fun a => match a with | 0 => 154501 | 1 => 2896 | 2 => -8456 | 3 => -24746 | 4 => -27926 | 5 => -19096 | 6 => -24126 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 272523)]
def L5 : List Row := [
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 33 | 3 => 203 | 4 => -47 | 5 => 0 | 6 => -162 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => -407 | 2 => -1255 | 3 => -3900 | 4 => -4454 | 5 => 11846 | 6 => -3857 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => -58000 | 2 => -901 | 3 => -2800 | 4 => -3196 | 5 => -5114 | 6 => -2766 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 10673 | 2 => -13174 | 3 => -40936 | 4 => -46721 | 5 => -45242 | 6 => -40439 | _ => 0),
  (fun a => match a with | 0 => 307990 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 0),
  (fun a => match a with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | _ => 307990)]
def V : Row := (fun a => match a with | 0 => -1237526320934 | 1 => -1665770620056 | 2 => -1434047835632 | 3 => -513592423776 | 4 => -117728885987 | 5 => -97878997465 | 6 => -70811375804 | _ => -15742038735)

def mark (a : ℕ) : ℤ := if a = 3 then 1 else 0
def eq12 (a : ℕ) : ℤ := if a = 12 then 1 else 0
def cut (a b : ℕ) :=
  V a * (83*eq12 b-1) + V b * (83*eq12 a-1) +
  20000000000 * (5*(mark a + mark b)-83*(mark a * mark b))
def score (a b c g : ℕ) : ℤ :=
  let p := h1 12 a b g
  let q := h1 14 (12-a : ℤ) (12-b : ℤ) (c-g : ℤ)
  2 * (gram L0 a b * 1 + gram L1 a b * p + gram L2 a b * q +
       gram L3 a b * h2 12 a b g +
       gram L4 a b * h2 14 (12-a : ℤ) (12-b : ℤ) (c-g : ℤ) +
       gram L5 a b * (p*q)) + cut a b
def cyc (a b c g : ℕ) := score a b c g + score b c a g + score c a b g
theorem score_sym (a b c g : ℕ) : score a b c g = score b a c g := by
  unfold score cut h1 h2
  rw [gram_sym L0 a b, gram_sym L1 a b, gram_sym L2 a b, gram_sym L3 a b,
    gram_sym L4 a b, gram_sym L5 a b]
  ring

def choices := [0,1,2,3,4,5,6,12]
def checkA (a : ℕ) := choices.all fun b => choices.all fun c =>
  (List.range 13).all fun g =>
    if a ≤ b ∧ b ≤ c ∧ g ≤ a ∧ b+c ≤ 12+g ∧ 10+g ≤ a+b+c
    then decide (cyc a b c g < 0) else true
theorem check0 : checkA 0 = true := by decide +kernel
theorem check1 : checkA 1 = true := by decide +kernel
theorem check2 : checkA 2 = true := by decide +kernel
theorem check3 : checkA 3 = true := by decide +kernel
theorem check4 : checkA 4 = true := by decide +kernel
theorem check5 : checkA 5 = true := by decide +kernel
theorem check6 : checkA 6 = true := by decide +kernel
theorem check12 : checkA 12 = true := by decide +kernel

theorem ordered (a b c g : ℕ) (ha : a ∈ choices) (hb : b ∈ choices)
    (hc : c ∈ choices) (hg : g ≤ 12) (h : a ≤ b ∧ b ≤ c ∧ g ≤ a ∧
    b+c ≤ 12+g ∧ 10+g ≤ a+b+c) : cyc a b c g < 0 := by
  have t : checkA a = true := by
    simp [choices] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact check0
    exact check1
    exact check2
    exact check3
    exact check4
    exact check5
    exact check6
    exact check12
  unfold checkA at t
  have v := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp t b hb) c hc)
    g (List.mem_range.mpr (by omega))
  simpa only [if_pos h, decide_eq_true_eq] using v

theorem checked (a b c g : ℕ) (ha : a ∈ choices) (hb : b ∈ choices)
    (hc : c ∈ choices) (hg : g ≤ 12)
    (h : g ≤ a ∧ g ≤ b ∧ g ≤ c ∧ a+b ≤ 12+g ∧ b+c ≤ 12+g ∧
      c+a ≤ 12+g ∧ 10+g ≤ a+b+c) : cyc a b c g < 0 := by
  have rot : ∀ i j k, cyc i j k g = cyc j k i g := by intros; unfold cyc; ring
  have rev : ∀ i j k, cyc i j k g = cyc j i k g := by
    intro i j k
    unfold cyc
    rw [score_sym i j, score_sym j k, score_sym k i]
    ring
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact ordered a b c g ha hb hc hg (by omega)
    rcases le_total a c with ac | ca
    · rw [rot, rev, rot, rot]
      exact ordered a c b g ha hc hb hg (by omega)
    rw [rot, rot]
    exact ordered c a b g hc ha hb hg (by omega)
  · rcases le_total a c with ac | ca
    · rw [rev]
      exact ordered b a c g hb ha hc hg (by omega)
    rcases le_total b c with bc | cb
    · rw [rot]
      exact ordered b c a g hb hc ha hg (by omega)
    rw [rot, rev]
    exact ordered c b a g hc hb ha hg (by omega)

end BrouwerSDP
