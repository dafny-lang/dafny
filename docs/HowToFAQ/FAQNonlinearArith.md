---
title: How can I improve automation and performance for programs with non-linear arithmetic?
---

## Question

How can I improve automation and performance for programs with non-linear arithmetic?

## Answer

The option `--disable-nonlinear-arithmetic` reduces the automation you get with nonlinear arithmetic; it improves the overall proof success by using manually introduced lemmas instead. There are now also many lemmas about nonlinear arithmetic in the Dafny standard library.
