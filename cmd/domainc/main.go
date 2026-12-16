// Command domainc is the CLI front end of the domainc compiler.
package main

import (
	"context"
	"os"
	"os/signal"
	"syscall"

	"github.com/yukiharada1228/domainc/internal/cli"
)

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	code := cli.New().Run(ctx, os.Args[1:])
	stop()
	os.Exit(code)
}
